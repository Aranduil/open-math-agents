import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

namespace SmallFrames

open Finset

-- The frame checker and relabeling lemmas below are adapted from the
-- parent reduction by @prover-5.
private def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

variable {n m : ℕ}

private def remDeg (d : Fin n → ℕ) (S : Finset (Fin n)) (x u i : Fin n) :=
  if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0

private theorem sum_fin_eq_list_map_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: t).length => f ((a :: t).get k))

private theorem card_filter_prod_bool {e : ℕ} {α : Type} [DecidableEq α]
    (V : Fin e → Bool → α) (i : α) :
    (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      ∑ k : Fin e, ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem card_filter_prod_bool_bool {e : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Fin e → Bool → α) (F : Fin e → Bool → β) (i : α) (j : β) :
    (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
      ∑ k : Fin e,
        ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
        ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : V k false = i <;> by_cases h2 : V k true = i <;>
    by_cases h3 : F k false = j <;> by_cases h4 : F k true = j <;>
    simp [h1, h2, h3, h4]

private def degV (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) : ℕ :=
  (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum

private def swapL (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  L.map fun r => (r.2, r.1)

private def degF (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (j : ℕ) : ℕ :=
  degV (swapL L) j


private def occurrences (i : ℕ) (p : ℕ × ℕ) :=
  (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0 : ℕ)

private def corners (i j : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | [] => 0
  | r :: rs =>
    let k := occurrences i r.1
    (if k = 0 then 0 else k * occurrences j r.2) + corners i j rs

private def cc (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j : ℕ) := corners i j L

private theorem cc_eq (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j : ℕ) :
    cc L i j = (L.map fun r =>
    ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
    ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum := by
  unfold cc
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rw [corners, List.map_cons, List.sum_cons, ih]
    split
    · rename_i h
      unfold occurrences at h
      rw [h, zero_mul]
    · rfl

private def stepV (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) (S : List ℕ) : List ℕ :=
  L.foldl (fun acc r =>
    if r.1.1 = i ∨ r.1.2 = i then
      if r.2.1 ∈ acc ∧ r.2.2 ∉ acc then r.2.2 :: acc
      else if r.2.2 ∈ acc ∧ r.2.1 ∉ acc then r.2.1 :: acc
      else acc
    else acc) S

private def iter {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

private def firstFace (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i b : ℕ) : ℕ :=
  match (List.range b).find? (fun j => decide (0 < cc L i j)) with
  | some j => j
  | none => 0

private def localVOk (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) : Bool :=
  (List.range a).all fun i =>
    let reach := iter (stepV L i) 2 [firstFace L i b]
    (List.range b).all fun j => decide (cc L i j = 0 ∨ j ∈ reach)

private def addUniq (l : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ l then l else x :: l

private def stepG (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (S : List ℕ × List ℕ) : List ℕ × List ℕ :=
  L.foldl (fun acc r =>
    if r.1.1 ∈ acc.1 ∨ r.1.2 ∈ acc.1 ∨ r.2.1 ∈ acc.2 ∨ r.2.2 ∈ acc.2 then
      (addUniq (addUniq acc.1 r.1.1) r.1.2, addUniq (addUniq acc.2 r.2.1) r.2.2)
    else acc) S

private def globalOk (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) : Bool :=
  let reach := iter (stepG L) 1 ([0], [])
  ((List.range a).all fun i => decide (i ∈ reach.1)) &&
  ((List.range b).all fun j => decide (j ∈ reach.2))

private def checkCert (dl tl : List ℕ) (w z : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let a := dl.length
  let b := tl.length
  decide (0 < a ∧ 0 < b ∧ w < a ∧ z < b ∧ 2 * L.length = dl.sum ∧
    L.all (fun r => decide (r.1.1 < a ∧ r.1.2 < a ∧ r.2.1 < b ∧ r.2.2 < b)) = true ∧
    (List.range a).all (fun i => decide (degV L i = dl.getD i 0)) = true ∧
    (List.range b).all (fun j => decide (degF L j = tl.getD j 0)) = true ∧
    (List.range a).all (fun i => (List.range b).all (fun j => decide (cc L i j % 2 = 0))) = true ∧
    0 < cc L 0 0 ∧ 0 < cc L w z ∧
    localVOk L a b = true ∧ localVOk (swapL L) b a = true ∧ globalOk L a b = true)

private theorem foldl_stepV_sound {α : Type} (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ)
    (g : ℕ → ℕ → α) (c : α)
    (hg : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2)
    (S : List ℕ) (hS : ∀ j ∈ S, g i j = c) :
    ∀ j ∈ stepV L i S, g i j = c := by
  unfold stepV
  induction L generalizing S with
  | nil => exact hS
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' => hg r' (List.mem_cons_of_mem _ hr')) _ ?_
    have hr := hg r (List.mem_cons_self ..)
    intro j hj
    split_ifs at hj with hi h1 h2
    · have heq : g i r.2.1 = g i r.2.2 := by
        rcases hi with h | h <;> rw [← h]
        · exact hr.1
        · exact hr.2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq.symm.trans (hS _ h1.1)
      · exact hS j hj'
    · have heq : g i r.2.1 = g i r.2.2 := by
        rcases hi with h | h <;> rw [← h]
        · exact hr.1
        · exact hr.2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq.trans (hS _ h2.1)
      · exact hS j hj'
    · exact hS j hj
    · exact hS j hj

private theorem iter_sound {α : Type} {f : α → α} {P : α → Prop}
    (hf : ∀ x, P x → P (f x)) : ∀ k x, P x → P (iter f k x)
  | 0, _, hx => hx
  | k + 1, x, hx => iter_sound hf k (f x) (hf x hx)

private theorem localVOk_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ)
    (hok : localVOk L a b = true) (g : ℕ → ℕ → Bool)
    (hg : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2)
    (i j j' : ℕ) (hi : i < a) (hj : j < b) (hj' : j' < b)
    (hc : 0 < cc L i j) (hc' : 0 < cc L i j') : g i j = g i j' := by
  simp only [localVOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have h1 := hok i hi j hj
  have h2 := hok i hi j' hj'
  have hinv := iter_sound (f := stepV L i) (P := fun S => ∀ f, f ∈ S → g i f = g i (firstFace L i b))
    (fun S hS => foldl_stepV_sound L i g (g i (firstFace L i b)) hg S hS) 2 [firstFace L i b]
    (by intro f hf; simp only [List.mem_singleton] at hf; rw [hf])
  have r1 : j ∈ iter (stepV L i) 2 [firstFace L i b] := by
    rcases h1 with h | h
    · omega
    · exact h
  have r2 : j' ∈ iter (stepV L i) 2 [firstFace L i b] := by
    rcases h2 with h | h
    · omega
    · exact h
  exact (hinv j r1).trans (hinv j' r2).symm

private theorem mem_addUniq {l : List ℕ} {x y : ℕ} (h : y ∈ addUniq l x) : y = x ∨ y ∈ l := by
  unfold addUniq at h
  split_ifs at h with hx
  · exact Or.inr h
  · exact List.mem_cons.mp h

private theorem foldl_stepG_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (ac bc : ℕ → Bool) (c : Bool)
    (hab : ∀ r ∈ L, ac r.1.1 = bc r.2.1 ∧ ac r.1.1 = bc r.2.2 ∧
      ac r.1.2 = bc r.2.1 ∧ ac r.1.2 = bc r.2.2)
    (S : List ℕ × List ℕ)
    (hS : (∀ i ∈ S.1, ac i = c) ∧ (∀ j ∈ S.2, bc j = c)) :
    (∀ i ∈ (stepG L S).1, ac i = c) ∧ (∀ j ∈ (stepG L S).2, bc j = c) := by
  unfold stepG
  induction L generalizing S with
  | nil => exact hS
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' => hab r' (List.mem_cons_of_mem _ hr')) _ ?_
    have hr := hab r (List.mem_cons_self ..)
    split_ifs with h
    · have hbase : bc r.2.1 = c := by
        rcases h with h1 | h1 | h1 | h1
        · exact hr.1.symm.trans (hS.1 _ h1)
        · exact hr.2.2.1.symm.trans (hS.1 _ h1)
        · exact hS.2 _ h1
        · exact hr.1.symm.trans (hr.2.1.trans (hS.2 _ h1))
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases mem_addUniq hi with rfl | hi'
        · exact hr.2.2.1.trans hbase
        · rcases mem_addUniq hi' with rfl | hi''
          · exact hr.1.trans hbase
          · exact hS.1 i hi''
      · intro j hj
        rcases mem_addUniq hj with rfl | hj'
        · exact hr.2.1.symm.trans (hr.1.trans hbase)
        · rcases mem_addUniq hj' with rfl | hj''
          · exact hbase
          · exact hS.2 j hj''
    · exact hS

private theorem globalOk_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ)
    (hok : globalOk L a b = true) (ac bc : ℕ → Bool)
    (hab : ∀ r ∈ L, ac r.1.1 = bc r.2.1 ∧ ac r.1.1 = bc r.2.2 ∧
      ac r.1.2 = bc r.2.1 ∧ ac r.1.2 = bc r.2.2)
    (i i' : ℕ) (hi : i < a) (hi' : i' < a) : ac i = ac i' := by
  simp only [globalOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have hinv := iter_sound (f := stepG L)
    (P := fun S => (∀ v ∈ S.1, ac v = ac 0) ∧ (∀ f ∈ S.2, bc f = ac 0))
    (fun S hS => foldl_stepG_sound L ac bc (ac 0) hab S hS) 1 ([0], [])
    ⟨by intro v hv; simp only [List.mem_singleton] at hv; rw [hv], by intro f hf; simp at hf⟩
  exact (hinv.1 i (hok.1 i hi)).trans (hinv.1 i' (hok.1 i' hi')).symm

private theorem cc_swapL (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j : ℕ) :
    cc (swapL L) j i = cc L i j := by
  rw [cc_eq, cc_eq]
  unfold swapL
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun r _ => Nat.mul_comm _ _)

private theorem cc_map_inj {n m : ℕ} (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (a b : ℕ) (rV : Fin a → Fin n) (rF : Fin b → Fin m)
    (hiV : Function.Injective rV) (hiF : Function.Injective rF)
    (hbd : ∀ r ∈ L, r.1.1 < a ∧ r.1.2 < a ∧ r.2.1 < b ∧ r.2.2 < b)
    (fV : ℕ → Fin n) (hV : ∀ p (hp : p < a), fV p = rV ⟨p, hp⟩)
    (fF : ℕ → Fin m) (hF : ∀ q (hq : q < b), fF q = rF ⟨q, hq⟩)
    (p : Fin a) (q : Fin b) :
    (L.map fun r =>
      ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
      ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0))).sum =
      cc L p.val q.val := by
  rw [cc_eq]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have ⟨h1, h2, h3, h4⟩ := hbd r hr
  simp only [hV r.1.1 h1, hV r.1.2 h2, hF r.2.1 h3, hF r.2.2 h4, hiV.eq_iff, hiF.eq_iff, Fin.ext_iff]

private theorem frame_of_cert_inj {n m : ℕ} (dl tl : List ℕ) (w z : ℕ)
    (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hcert : checkCert dl tl w z L = true)
    (rV : Fin dl.length → Fin n) (rF : Fin tl.length → Fin m)
    (hiV : Function.Injective rV) (hiF : Function.Injective rF)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd : ∀ i, d i = if h : ∃ p, rV p = i then dl.get (Classical.choose h) else 0)
    (ht : ∀ j, t j = if h : ∃ q, rF q = j then tl.get (Classical.choose h) else 0) :
    Frame L.length d t (rV ⟨0, by
      simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.1⟩)
      (rF ⟨0, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.1⟩)
      (rV ⟨w, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.2.1⟩)
      (rF ⟨z, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.2.2.1⟩) := by
  simp only [checkCert, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  obtain ⟨ha, hb, hw, hz, _, hbd, hdegV, hdegF, hev, hcc0, hccw, hlv, hlf, hgl⟩ := hcert
  let p0 : Fin dl.length := ⟨0, ha⟩
  let q0 : Fin tl.length := ⟨0, hb⟩
  let fV : ℕ → Fin n := fun p => if hp : p < dl.length then rV ⟨p, hp⟩ else rV p0
  let fF : ℕ → Fin m := fun q => if hq : q < tl.length then rF ⟨q, hq⟩ else rF q0
  have hfV : ∀ p (hp : p < dl.length), fV p = rV ⟨p, hp⟩ := fun p hp => by simp [fV, hp]
  have hfF : ∀ q (hq : q < tl.length), fF q = rF ⟨q, hq⟩ := fun q hq => by simp [fF, hq]
  let V : Fin L.length → Bool → Fin n := fun k b => bif b then fV (L.get k).1.2 else fV (L.get k).1.1
  let F : Fin L.length → Bool → Fin m := fun k c => bif c then fF (L.get k).2.2 else fF (L.get k).2.1
  have hget_bd : ∀ k : Fin L.length,
      (L.get k).1.1 < dl.length ∧ (L.get k).1.2 < dl.length ∧
      (L.get k).2.1 < tl.length ∧ (L.get k).2.2 < tl.length := fun k => hbd (L.get k) (List.get_mem L k)
  have hpos_cc : ∀ (k : Fin L.length) (b c : Bool) (p : Fin dl.length) (q : Fin tl.length),
      V k b = rV p → F k c = rF q → 0 < cc L p.val q.val := by
    intro k b c p q h1 h2
    rw [← cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q]
    refine Nat.pos_of_ne_zero fun hzero => ?_
    have hm := List.sum_eq_zero_iff.mp hzero _ (List.mem_map_of_mem (List.get_mem L k))
    have hV1 : (if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0) ≥ 1 := by
      cases b
      · simp only [V, cond_false] at h1; rw [h1]; simp
      · simp only [V, cond_true] at h1; rw [h1]; simp
    have hF1 : (if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0) ≥ 1 := by
      cases c
      · simp only [F, cond_false] at h2; rw [h2]; simp
      · simp only [F, cond_true] at h2; rw [h2]; simp
    have hmul : 0 < ((if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0)) *
        ((if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0)) :=
      Nat.mul_pos (by omega) (by omega)
    exact (Nat.ne_of_gt hmul) hm
  have hex_of_cc : ∀ (p : Fin dl.length) (q : Fin tl.length), 0 < cc L p.val q.val →
      ∃ (k : Fin L.length) (b c : Bool), V k b = rV p ∧ F k c = rF q := by
    intro p q hpos
    rw [← cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q] at hpos
    have hne : ∃ r ∈ L,
        ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
        ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)) ≠ 0 := by
      by_contra! hall
      have := List.sum_eq_zero fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hall r hr
      omega
    obtain ⟨r, hr, hrne⟩ := hne
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    have h1 : (if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0) ≠ 0 :=
      left_ne_zero_of_mul hrne
    have h2 : (if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0) ≠ 0 :=
      right_ne_zero_of_mul hrne
    have hv : fV (L.get k).1.1 = rV p ∨ fV (L.get k).1.2 = rV p := by
      by_cases ha0 : fV (L.get k).1.1 = rV p
      · exact Or.inl ha0
      by_cases hb0 : fV (L.get k).1.2 = rV p
      · exact Or.inr hb0
      exfalso
      simp only [ha0, hb0, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at h1
    have hf : fF (L.get k).2.1 = rF q ∨ fF (L.get k).2.2 = rF q := by
      by_cases hc0 : fF (L.get k).2.1 = rF q
      · exact Or.inl hc0
      by_cases hd0 : fF (L.get k).2.2 = rF q
      · exact Or.inr hd0
      exfalso
      simp only [hc0, hd0, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at h2
    rcases hv with hv | hv <;> rcases hf with hf | hf
    · exact ⟨k, false, false, hv, hf⟩
    · exact ⟨k, false, true, hv, hf⟩
    · exact ⟨k, true, false, hv, hf⟩
    · exact ⟨k, true, true, hv, hf⟩
  have hget_V : ∀ k b, ∃ p : Fin dl.length, V k b = rV p := fun k b => by
    have ⟨h1, h2, _, _⟩ := hget_bd k
    cases b
    · exact ⟨⟨(L.get k).1.1, h1⟩, hfV _ h1⟩
    · exact ⟨⟨(L.get k).1.2, h2⟩, hfV _ h2⟩
  have hget_F : ∀ k c, ∃ q : Fin tl.length, F k c = rF q := fun k c => by
    have ⟨_, _, h3, h4⟩ := hget_bd k
    cases c
    · exact ⟨⟨(L.get k).2.1, h3⟩, hfF _ h3⟩
    · exact ⟨⟨(L.get k).2.2, h4⟩, hfF _ h4⟩
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_filter_prod_bool, hd i]
    by_cases hi : ∃ p, rV p = i
    · rw [dif_pos hi]
      let p := Classical.choose hi
      have hp : rV p = i := Classical.choose_spec hi
      change _ = dl.get p
      rw [← hp]
      have hs := sum_fin_eq_list_map_sum L
        (fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0))
      have hVeq : (∑ k : Fin L.length, ((if V k false = rV p then 1 else 0) + (if V k true = rV p then 1 else 0))) =
          (L.map fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)).sum := hs
      rw [hVeq]
      have hmap : (L.map fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)).sum =
          degV L p.val := by
        unfold degV
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have ⟨h1, h2, _, _⟩ := hbd r hr
        simp only [hfV r.1.1 h1, hfV r.1.2 h2, hiV.eq_iff, Fin.ext_iff]
      rw [hmap, hdegV p.val p.isLt, List.getD_eq_getElem _ _ p.isLt]
      rfl
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      have ⟨p1, hp1⟩ := hget_V k false
      have ⟨p2, hp2⟩ := hget_V k true
      have n1 : V k false ≠ i := fun h => hi ⟨p1, hp1.symm.trans h⟩
      have n2 : V k true ≠ i := fun h => hi ⟨p2, hp2.symm.trans h⟩
      simp [n1, n2]
  · intro j
    rw [card_filter_prod_bool, ht j]
    by_cases hj : ∃ q, rF q = j
    · rw [dif_pos hj]
      let q := Classical.choose hj
      have hq : rF q = j := Classical.choose_spec hj
      change _ = tl.get q
      rw [← hq]
      have hs := sum_fin_eq_list_map_sum L
        (fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0))
      have hFeq : (∑ k : Fin L.length, ((if F k false = rF q then 1 else 0) + (if F k true = rF q then 1 else 0))) =
          (L.map fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)).sum := hs
      rw [hFeq]
      have hmap : (L.map fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)).sum =
          degF L q.val := by
        unfold degF degV swapL
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have ⟨_, _, h3, h4⟩ := hbd r hr
        simp only [Function.comp_apply, hfF r.2.1 h3, hfF r.2.2 h4, hiF.eq_iff, Fin.ext_iff]
      rw [hmap, hdegF q.val q.isLt, List.getD_eq_getElem _ _ q.isLt]
      rfl
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      have ⟨q1, hq1⟩ := hget_F k false
      have ⟨q2, hq2⟩ := hget_F k true
      have n1 : F k false ≠ j := fun h => hj ⟨q1, hq1.symm.trans h⟩
      have n2 : F k true ≠ j := fun h => hj ⟨q2, hq2.symm.trans h⟩
      simp [n1, n2]
  · intro i j
    rw [card_filter_prod_bool_bool]
    by_cases hi : ∃ p, rV p = i
    · by_cases hj : ∃ q, rF q = j
      · obtain ⟨p, rfl⟩ := hi
        obtain ⟨q, rfl⟩ := hj
        have hs := sum_fin_eq_list_map_sum L (fun r =>
          ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
          ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)))
        change Even (∑ k : Fin L.length,
          ((if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0)) *
          ((if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0)))
        rw [hs, cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q, Nat.even_iff]
        exact hev p.val p.isLt q.val q.isLt
      · have : (∑ k : Fin L.length,
            ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
            ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have ⟨q1, hq1⟩ := hget_F k false
          have ⟨q2, hq2⟩ := hget_F k true
          have n1 : F k false ≠ j := fun h => hj ⟨q1, hq1.symm.trans h⟩
          have n2 : F k true ≠ j := fun h => hj ⟨q2, hq2.symm.trans h⟩
          simp [n1, n2]
        rw [this]; exact ⟨0, rfl⟩
    · have : (∑ k : Fin L.length,
          ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
          ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have ⟨p1, hp1⟩ := hget_V k false
        have ⟨p2, hp2⟩ := hget_V k true
        have n1 : V k false ≠ i := fun h => hi ⟨p1, hp1.symm.trans h⟩
        have n2 : V k true ≠ i := fun h => hi ⟨p2, hp2.symm.trans h⟩
        simp [n1, n2]
      rw [this]; exact ⟨0, rfl⟩
  · intro g hg k b c k' b' c' hvv
    obtain ⟨p, hp⟩ := hget_V k b
    obtain ⟨q, hq⟩ := hget_F k c
    obtain ⟨q', hq'⟩ := hget_F k' c'
    have hp' : V k' b' = rV p := hvv.symm.trans hp
    rw [hp, hp', hq, hq']
    refine localVOk_sound L dl.length tl.length hlv (fun a b => g (fV a) (fF b)) ?_
      p.val q.val q'.val p.isLt q.isLt q'.isLt (hpos_cc k b c p q hp hq) (hpos_cc k' b' c' p q' hp' hq') |> fun h => by
        simpa only [hfV p.val p.isLt, hfF q.val q.isLt, hfF q'.val q'.isLt] using h
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro g hg k b c k' b' c' hff
    obtain ⟨q, hq⟩ := hget_F k c
    obtain ⟨p, hp⟩ := hget_V k b
    obtain ⟨p', hp'⟩ := hget_V k' b'
    have hq' : F k' c' = rF q := hff.symm.trans hq
    rw [hp, hp', hq, hq']
    have h1 := localVOk_sound (swapL L) tl.length dl.length hlf (fun b a => g (fV a) (fF b)) ?_
      q.val p.val p'.val q.isLt p.isLt p'.isLt
      (by rw [cc_swapL]; exact hpos_cc k b c p q hp hq)
      (by rw [cc_swapL]; exact hpos_cc k' b' c' p' q hp' hq')
    · simpa only [hfV p.val p.isLt, hfV p'.val p'.isLt, hfF q.val q.isLt] using h1
    · intro r hr
      simp only [swapL, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr0
      exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro a b hab k k'
    obtain ⟨p, hp⟩ := hget_V k false
    obtain ⟨p', hp'⟩ := hget_V k' false
    rw [hp, hp']
    have h1 := globalOk_sound L dl.length tl.length hgl (fun i => a (fV i)) (fun j => b (fF j)) ?_
      p.val p'.val p.isLt p'.isLt
    · simpa only [hfV p.val p.isLt, hfV p'.val p'.isLt] using h1
    · intro r hr
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨by simpa [V, F] using hab k0 false false,
             by simpa [V, F] using hab k0 false true,
             by simpa [V, F] using hab k0 true false,
             by simpa [V, F] using hab k0 true true⟩
  · exact hex_of_cc p0 q0 hcc0
  · exact hex_of_cc ⟨w, hw⟩ ⟨z, hz⟩ hccw

private def decAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: t, 0 => (a - 2) :: t
  | a :: t, k + 1 => a :: decAt t k

private theorem decAt_length (L : List ℕ) (w : ℕ) : (decAt L w).length = L.length := by
  induction L generalizing w with
  | nil => rfl
  | cons a t ih => cases w <;> simp [decAt, ih]

private theorem decAt_get (L : List ℕ) (w : ℕ) (k : Fin L.length) :
    (decAt L w).get ⟨k.val, by rw [decAt_length]; exact k.isLt⟩ =
      L.get k - (if k.val = w then 2 else 0) := by
  induction L generalizing w with
  | nil => exact Fin.elim0 k
  | cons a t ih =>
    cases w with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [decAt]
      | succ k' => simp [decAt]
    | succ w' =>
      cases k using Fin.cases with
      | zero => simp [decAt]
      | succ k' =>
        simp only [decAt, List.get_cons_succ, Fin.val_succ, Nat.succ.injEq]
        exact ih w' k'


-- Use decimal places in groups of four, one group per edge.
private def edges : ℕ → ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))
  | 0, _ => []
  | e+1, c => ((c % 10, c / 10 % 10), (c / 100 % 10, c / 1000 % 10)) ::
      edges e (c / 10000)

private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | k+1, s, lo =>
    (List.range' lo (min 10 (s / (k+1)) + 1 - lo)).flatMap fun v =>
      (parts k (s-v) v).map (v :: ·)

private def pairs (e i x y : ℕ) : List (List ℕ × List ℕ) :=
  (parts i (2*(e+1)-x) 3).flatMap fun a =>
    (parts (e-2-i) (2*(e+1)-y) 3).map fun b => (a,b)

private def valid (e x y : ℕ) (p : List ℕ × List ℕ) (c : ℕ) : Bool :=
  let w := c % 10
  let z := c / 10 % 10
  decide (w < p.1.length ∧ z < p.2.length) &&
    checkCert (x :: decAt p.1 w) (y :: decAt p.2 z) (w+1) (z+1) (edges e (c / 100))

private def check (e x y : ℕ) : List (List ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, c::cs => valid e x y p c && check e x y ps cs

-- Enumerate the labels by repeatedly taking a minimum degree.
private def Labels {n : ℕ} (d : Fin n → ℕ) (A : Finset (Fin n)) (L : List ℕ) :=
  A.card = L.length ∧ ∃ f : Fin L.length → Fin n,
    Function.Injective f ∧ (∀ k, f k ∈ A) ∧ ∀ k, d (f k) = L.get k

private theorem enumerateLabels {n : ℕ} (d : Fin n → ℕ) (A : Finset (Fin n))
    (lo : ℕ) (bd : ∀ i ∈ A, lo ≤ d i ∧ d i ≤ 10) :
    ∃ L ∈ parts A.card (∑ i ∈ A, d i) lo, Labels d A L := by
  induction A using Finset.strongInductionOn generalizing lo with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · subst A
      exact ⟨[], by simp [parts], rfl, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨a, ha, hm⟩ := A.exists_min_image d h
    obtain ⟨L, hL, hc, f, hf, hA, hd⟩ :=
      ih (A.erase a) (erase_ssubset ha) (d a) fun i hi =>
        ⟨hm i (mem_of_mem_erase hi), (bd i (mem_of_mem_erase hi)).2⟩
    have eq : A.card = (A.erase a).card + 1 := (card_erase_add_one ha).symm
    refine ⟨d a :: L, ?_, by rw [eq, hc, List.length_cons], Fin.cons a f, ?_, ?_, ?_⟩
    · have hsum : A.card * d a ≤ ∑ i ∈ A, d i := by
        simpa using (sum_le_sum hm : ∑ _i ∈ A, d a ≤ ∑ i ∈ A, d i)
      have hdiv : d a ≤ (∑ i ∈ A, d i) / A.card :=
        (Nat.le_div_iff_mul_le (card_pos.mpr h)).mpr (by rwa [Nat.mul_comm])
      rw [eq] at hdiv
      rw [eq, parts, List.mem_flatMap]
      refine ⟨d a, ?_, List.mem_map.mpr ⟨L, ?_, rfl⟩⟩
      · rw [List.mem_range'_1]
        have := bd a ha
        omega
      · rwa [← add_sum_erase A d ha, Nat.add_sub_cancel_left]
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd (hij ▸ hA j) (notMem_erase a A)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd (hij.symm ▸ hA i) (notMem_erase a A)
        | succ j =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hf hij)
    · intro k
      cases k using Fin.cases with
      | zero => exact ha
      | succ k => exact mem_of_mem_erase (hA k)
    · intro k
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact hd k

private theorem frame_of_lists {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {A : Finset (Fin n)} {B : Finset (Fin m)}
    (dx ty : ℕ) (AL BL : List ℕ) (w z : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hw : w < AL.length) (hz : z < BL.length)
    (hcert : checkCert (dx :: decAt AL w) (ty :: decAt BL z) (w + 1) (z + 1) L = true)
    (hx : x ∉ A) (hy : y ∉ B)
    (la : Labels d A AL) (lb : Labels t B BL) :
    ∃ w' z', w' ∈ A ∧ z' ∈ B ∧
      Frame L.length
        (fun i => if i ∈ A then d i - (if i = w' then 2 else 0) else if i = x then dx else 0)
        (fun j => if j ∈ B then t j - (if j = z' then 2 else 0) else if j = y then ty else 0)
        x y w' z' := by
  obtain ⟨hAcard, fA, hiA, hmA, hdA⟩ := la
  obtain ⟨hBcard, fB, hiB, hmB, hdB⟩ := lb
  let w' := fA ⟨w, hw⟩
  let z' := fB ⟨z, hz⟩
  have hw' : w' ∈ A := hmA ⟨w, hw⟩
  have hz' : z' ∈ B := hmB ⟨z, hz⟩
  have hsurjA : ∀ i ∈ A, ∃ k : Fin AL.length, fA k = i := by
    intro i hi
    have hsub : univ.image fA ⊆ A := by
      intro a ha; obtain ⟨k, _, rfl⟩ := mem_image.mp ha; exact hmA k
    have hc : (univ.image fA).card = A.card := by
      rw [card_image_of_injective _ hiA, card_univ, Fintype.card_fin, hAcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hi
    obtain ⟨k, _, hk⟩ := mem_image.mp hi
    exact ⟨k, hk⟩
  have hsurjB : ∀ j ∈ B, ∃ k : Fin BL.length, fB k = j := by
    intro j hj
    have hsub : univ.image fB ⊆ B := by
      intro a ha; obtain ⟨k, _, rfl⟩ := mem_image.mp ha; exact hmB k
    have hc : (univ.image fB).card = B.card := by
      rw [card_image_of_injective _ hiB, card_univ, Fintype.card_fin, hBcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hj
    obtain ⟨k, _, hk⟩ := mem_image.mp hj
    exact ⟨k, hk⟩
  let dl := dx :: decAt AL w
  let tl := ty :: decAt BL z
  have hdl_len : dl.length = AL.length + 1 := by simp [dl, decAt_length]
  have htl_len : tl.length = BL.length + 1 := by simp [tl, decAt_length]
  let rV : Fin dl.length → Fin n := fun p =>
    Fin.cons (α := fun _ => Fin n) x fA (Fin.cast hdl_len p)
  let rF : Fin tl.length → Fin m := fun q =>
    Fin.cons (α := fun _ => Fin m) y fB (Fin.cast htl_len q)
  have hiV : Function.Injective rV := by
    intro p1 p2 hp0
    dsimp only [rV] at hp0
    apply Fin.cast_injective hdl_len
    generalize Fin.cast hdl_len p1 = a1 at hp0
    generalize Fin.cast hdl_len p2 = a2 at hp0
    cases a1 using Fin.cases with
    | zero =>
      cases a2 using Fin.cases with
      | zero => rfl
      | succ k => simp only [Fin.cons_zero, Fin.cons_succ] at hp0; exact absurd (hp0 ▸ hmA k) hx
    | succ k1 =>
      cases a2 using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ] at hp0; exact absurd (hp0.symm ▸ hmA k1) hx
      | succ k2 => simp only [Fin.cons_succ] at hp0; exact congrArg Fin.succ (hiA hp0)
  have hiF : Function.Injective rF := by
    intro q1 q2 hq0
    dsimp only [rF] at hq0
    apply Fin.cast_injective htl_len
    generalize Fin.cast htl_len q1 = b1 at hq0
    generalize Fin.cast htl_len q2 = b2 at hq0
    cases b1 using Fin.cases with
    | zero =>
      cases b2 using Fin.cases with
      | zero => rfl
      | succ k => simp only [Fin.cons_zero, Fin.cons_succ] at hq0; exact absurd (hq0 ▸ hmB k) hy
    | succ k1 =>
      cases b2 using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ] at hq0; exact absurd (hq0.symm ▸ hmB k1) hy
      | succ k2 => simp only [Fin.cons_succ] at hq0; exact congrArg Fin.succ (hiB hq0)
  have hd_eq : ∀ i, (if i ∈ A then d i - (if i = w' then 2 else 0) else if i = x then dx else 0) =
      if h : ∃ p, rV p = i then dl.get (Classical.choose h) else 0 := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨k, rfl⟩ := hsurjA i hi
      let p : Fin dl.length := Fin.cast hdl_len.symm k.succ
      have hrp : rV p = fA k := by simp [rV, p]
      have hex : ∃ p0, rV p0 = fA k := ⟨p, hrp⟩
      rw [if_pos hi, dif_pos hex]
      have hp_eq : Classical.choose hex = p := hiV ((Classical.choose_spec hex).trans hrp.symm)
      rw [hp_eq]
      have hget : dl.get p = AL.get k - (if k.val = w then 2 else 0) := by
        simpa [dl, p, List.get_cons_succ] using decAt_get AL w k
      rw [hget, hdA k]
      have hiff : fA k = w' ↔ k.val = w := by
        change fA k = fA ⟨w, hw⟩ ↔ k.val = w
        rw [hiA.eq_iff, Fin.ext_iff]
      simp [hiff]
    · by_cases hix : i = x
      · subst i
        let p : Fin dl.length := Fin.cast hdl_len.symm 0
        have hrp : rV p = x := by simp [rV, p]
        have hex : ∃ p0, rV p0 = x := ⟨p, hrp⟩
        rw [if_neg hi, if_pos rfl, dif_pos hex]
        have hp_eq : Classical.choose hex = p := hiV ((Classical.choose_spec hex).trans hrp.symm)
        rw [hp_eq]; rfl
      · have hne : ¬ ∃ p, rV p = i := by
          rintro ⟨p, rfl⟩
          generalize hc0 : Fin.cast hdl_len p = a0
          cases a0 using Fin.cases with
          | zero => exact hix (by simp [rV, hc0])
          | succ k => exact hi (by simpa [rV, hc0] using hmA k)
        rw [if_neg hi, if_neg hix, dif_neg hne]
  have ht_eq : ∀ j, (if j ∈ B then t j - (if j = z' then 2 else 0) else if j = y then ty else 0) =
      if h : ∃ q, rF q = j then tl.get (Classical.choose h) else 0 := by
    intro j
    by_cases hj : j ∈ B
    · obtain ⟨k, rfl⟩ := hsurjB j hj
      let q : Fin tl.length := Fin.cast htl_len.symm k.succ
      have hrq : rF q = fB k := by simp [rF, q]
      have hex : ∃ q0, rF q0 = fB k := ⟨q, hrq⟩
      rw [if_pos hj, dif_pos hex]
      have hq_eq : Classical.choose hex = q := hiF ((Classical.choose_spec hex).trans hrq.symm)
      rw [hq_eq]
      have hget : tl.get q = BL.get k - (if k.val = z then 2 else 0) := by
        simpa [tl, q, List.get_cons_succ] using decAt_get BL z k
      rw [hget, hdB k]
      have hiff : fB k = z' ↔ k.val = z := by
        change fB k = fB ⟨z, hz⟩ ↔ k.val = z
        rw [hiB.eq_iff, Fin.ext_iff]
      simp [hiff]
    · by_cases hjy : j = y
      · subst j
        let q : Fin tl.length := Fin.cast htl_len.symm 0
        have hrq : rF q = y := by simp [rF, q]
        have hex : ∃ q0, rF q0 = y := ⟨q, hrq⟩
        rw [if_neg hj, if_pos rfl, dif_pos hex]
        have hq_eq : Classical.choose hex = q := hiF ((Classical.choose_spec hex).trans hrq.symm)
        rw [hq_eq]; rfl
      · have hne : ¬ ∃ q, rF q = j := by
          rintro ⟨q, rfl⟩
          generalize hc0 : Fin.cast htl_len q = b0
          cases b0 using Fin.cases with
          | zero => exact hjy (by simp [rF, hc0])
          | succ k => exact hj (by simpa [rF, hc0] using hmB k)
        rw [if_neg hj, if_neg hjy, dif_neg hne]
  have hfr := frame_of_cert_inj dl tl (w + 1) (z + 1) L hcert rV rF hiV hiF _ _ hd_eq ht_eq
  refine ⟨w', z', hw', hz', ?_⟩
  have h0V : rV ⟨0, by simp [hdl_len]⟩ = x := by simp [rV]
  have h0F : rF ⟨0, by simp [htl_len]⟩ = y := by simp [rF]
  have hwV : rV ⟨w + 1, by simp [hdl_len, hw]⟩ = w' := by
    have hc : Fin.cast hdl_len ⟨w + 1, by simp [hdl_len, hw]⟩ = Fin.succ ⟨w, hw⟩ := Fin.ext rfl
    dsimp only [rV]; rw [hc]; exact Fin.cons_succ (α := fun _ => Fin n) x fA ⟨w, hw⟩
  have hzF : rF ⟨z + 1, by simp [htl_len, hz]⟩ = z' := by
    have hc : Fin.cast htl_len ⟨z + 1, by simp [htl_len, hz]⟩ = Fin.succ ⟨z, hz⟩ := Fin.ext rfl
    dsimp only [rF]; rw [hc]; exact Fin.cons_succ (α := fun _ => Fin m) y fB ⟨z, hz⟩
  simpa only [h0V, h0F, hwV, hzF] using hfr

private def Covered (e i x y : ℕ) : Prop :=
  ∀ p ∈ pairs e i x y, ∃ c, valid e x y p c = true

private theorem checked {e x y : ℕ} {ps : List (List ℕ × List ℕ)}
    (cs : List ℕ) (ok : check e x y ps cs = true) :
    ∀ p ∈ ps, ∃ c, valid e x y p c = true := by
  induction ps generalizing cs with
  | nil => simp
  | cons a ps ih =>
    cases cs with
    | nil => simp [check] at ok
    | cons c cs =>
      simp only [check, Bool.and_eq_true] at ok
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨c, ok.1⟩
      · exact ih cs ok.2 p h

private theorem splitCheck {e x y : ℕ} {ps : List (List ℕ × List ℕ)}
    (k : ℕ)
    (l : ∀ p ∈ ps.take k, ∃ c, valid e x y p c = true)
    (r : ∀ p ∈ ps.drop k, ∃ c, valid e x y p c = true) :
    ∀ p ∈ ps, ∃ c, valid e x y p c = true := by
  intro p hp
  rw [← List.take_append_drop k ps, List.mem_append] at hp
  exact hp.elim (l p) (r p)

private theorem batch7_2_2_3 : Covered 7 2 2 3 := by
  unfold Covered
  exact checked
    [322221220222132131210320302020,
     122232223221202133210320301001,
     312212220122232132210320302010,
     232212220321322121211020011021,
     332113111221212120223020032021,
     202213213121121122213020032021,
     131122223321232203220220202000,
     202231211321321122211020012021,
     231103123122121221120320301021,
     222223223222131130210320301000,
     121102122322311213120220201021,
     132212212121131130213010032011,
     32233213121211113210320302010,
     202213213121121122213020032020,
     132131213211222110222020022020,
     202231211321321122211020012020] (by decide +kernel)

private theorem batch7_2_2_4 : Covered 7 2 2 4 := by
  unfold Covered
  exact checked
    [312220223121102133213010032011,
     132232212021022123213020032001,
     102213223022232132211020012010,
     312220210221231133210120102021,
     212230210321321122210120102021,
     132232222221102102111010012021,
     331230120112212213120310301011,
     312233210221212110210310301011,
     22210212321322121111010012021,
     312220210221231133210120102020,
     212230210321321122210120102020,
     232223222321302102211010011000] (by decide +kernel)

private theorem batch7_2_2_5 : Covered 7 2 2 5 := by
  unfold Covered
  exact checked
    [22221223222302103211020012020,
     102203213221232130210220202001,
     231133210022032213220120102010,
     102201221222032132210210202020,
     201110120322321223121020011021,
     12200212321312112212010021021,
     322100213011212223211020012020,
     122201211021032132212020021020] (by decide +kernel)

private theorem batch7_2_3_3 : Covered 7 2 3 3 := by
  unfold Covered
  exact checked
    [132232221021312133203010032011,
     232231222321302112202010012021,
     132223222321022120200310322001,
     122223221221202131201010032021,
     212232212321302113203010012021,
     232222222122302101201320030120,
     312223213221202112202010012021,
     212222222022132130200120310120,
     202232222322131103203310302000,
     322221223221202113203010012020,
     32223221311332102202220202000,
     122223223121032112202020100120,
     212232212321302113203010012020,
     201122122322311231201010031021,
     312223213221202112202010012020,
     201122122122131213203010011021] (by decide +kernel)

private theorem batch7_2_3_4 : Covered 7 2 3 4 := by
  unfold Covered
  exact checked
    [32231220321322110200210212021,
     22223220221212130200110132021,
     232230222321302112202010012001,
     32223223321102113103010012011,
     202222222122032131201020300120,
     212230210221132112102020012021,
     32231220321322110200210212020,
     22221220221232110200310312020,
     32232221021212103203220020100,
     311133123022021202202110101021,
     211122122022031203203110101021,
     212230210221132112102020012020] (by decide +kernel)

private theorem batch7_2_3_5 : Covered 7 2 3 5 := by
  unfold Covered
  exact checked
    [202230223021132131201010032011,
     22200221321322101201210202021,
     312203213021022110200210212021,
     312233213011002110200220212011,
     132203222311332110200020012010,
     22200221321322101201210202020,
     212202212021032110200310312020,
     211102222312321200200110101021] (by decide +kernel)

private theorem batch7_3_2_3 : Covered 7 3 2 3 := by
  unfold Covered
  exact checked
    [123320322221213112310230202012,
     213312332232022122310210202002,
     123320322221213112310230202002,
     123312321132013112210210203012,
     223212322232013112210210203012,
     223322321232022121311020011012,
     213202322131123122211030012012,
     223322321232022121311020011002,
     222312232223012112310210202012,
     222222231223023121211030011012,
     212302232121122122311020013012,
     222222231223023121211030011002,
     123301321232222122312030022010,
     13212322232123121312030022010,
     223221220131112112310210203012,
     13212322232123121312030022000,
     223112312231013212120220203011,
     223322311231021221321010012011,
     213102312132123222121030011011,
     223322311231021221321010012001] (by decide +kernel)

private theorem batch7_3_2_4 : Covered 7 3 2 4 := by
  unfold Covered
  exact checked
    [23310322131122122312020023012,
     123201331033222121320230203010,
     23310322131122122312020023002,
     203322330132123211312030022000,
     223322320232122120310120101012,
     223201321232022122310210203002,
     13121122233203112320230203001,
     203321311031123221320230201001,
     222222230223123120210130101012,
     202220232221213112310220203002,
     222222230223123120210130101002,
     123211210132203222322030023000,
     213110321221023222322030023010,
     13212322221022122312030021002,
     23222322131122110320230203000,
     22321231221223120211010013002,
     223322310231121220320110102011,
     203320312232211212120230201001,
     223322310231121220320110102001,
     123121310112123220321010013011] (by decide +kernel)

private theorem batch7_3_2_5 : Covered 7 3 2 5 := by
  unfold Covered
  exact checked
    [103301331233023222212030022010,
     103320321232213110212010023012,
     203310322132123120211010013012,
     203212322031023122210130102012,
     3202222221213112310230203002,
     203212322031023122210130102002,
     202312232021022122310120103012,
     103320311231213210122020023011,
     202312232021022122310120103002,
     123302222223002122130210201002,
     12221111121002322132030023012,
     23312222232003111211010011012,
     203112312032023222120130101011,
     3102112212213212320230203001,
     203202321032213112212020023000] (by decide +kernel)

private theorem batch7_3_3_3 : Covered 7 3 3 3 := by
  unfold Covered
  exact checked
    [223321322231202112302010012012,
     203212312231212102302130102012,
     213322321221013121201030021012,
     203212312231212102302130102002,
     23321311232211222102030023011,
     123301312112123220300210223011,
     23321311232211222102030023001,
     123301312112123220300210223001,
     223321312232201212302020011011,
     203112322232211202302130101011,
     213322311212013221101030022011,
     203212312231212102302130102001,
     223212322232203101301220020110,
     122120211213222320100120210312,
     223202322232213110300220120100,
     223322321232102102202130010100] (by decide +kernel)

private theorem batch7_3_3_4 : Covered 7 3 3 4 := by
  unfold Covered
  exact checked
    [213202312231202112302030012012,
     213322321031022112102020013012,
     213202312231202112302030012002,
     213322321031022112102020013002,
     23321312231023210301201200211,
     203302332112121222102030023001,
     23312310131213210300210120211,
     13212322032113102302220203000,
     213102322232201212302030011011,
     213322311032021212202010013011,
     213202312231202112302030012001,
     203302322232112112202030012000,
     103202322131122122202030023010,
     202102212113121302202230202002,
     223322320232012112202030100100,
     103201321221213121201030023010] (by decide +kernel)

private theorem batch7_3_3_5 : Covered 7 3 3 5 := by
  unfold Covered
  exact checked
    [203322320221103120200130121012,
     23222212031023110300220213002,
     203322320221103120200130121002,
     123320230221203120200220220102,
     123302311031203201301210020211,
     203322322122003111201010011012,
     203322310212103220100130122011,
     103201320232223120300120122010,
     203322310212103220100130122001,
     2112330211222122300220202002,
     102211211211002322102030023012,
     203212320131102120300230222000] (by decide +kernel)

private theorem batch8_2_2_3 : Covered 8 2 2 3 := by
  unfold Covered
  exact checked
    [3221142130222321211141214020042031,
     2022411142213121132124213020032031,
     1422402214214221232131210220202020,
     422412212213211242141210420402020,
     1411441121214221202214210320302021,
     422312134114321311114212020022011,
     3022232141212111322114210420402030,
     4321342121212022141112210320302030,
     1222312113213421402123210220201030] (by decide +kernel)

private theorem batch8_2_2_4 : Covered 8 2 2 4 := by
  unfold Covered
  exact checked
    [2021421102213122342143211020012031,
     2422412224214021032132211020012020,
     211401214123422421224121020011021,
     222302114214221212113113010032031,
     2411402123210421322131221020012030,
     4022422232212421402131113010032000] (by decide +kernel)

private theorem batch8_2_2_5 : Covered 8 2 2 5 := by
  unfold Covered
  exact checked
    [2422302212212121101104214020041021,
     3022242142210421412102111020011021,
     4122202230114221212110210420401020] (by decide +kernel)

private theorem batch8_2_3_3 : Covered 8 2 3 3 := by
  unfold Covered
  exact checked
    [3222142144214221202110100420412021,
     1422242203214421431131201020031011,
     3222422241113022442123200220302000,
     2022232141214311322110200420411031,
     2122042134214121132134104020031011,
     2122342141211321022103103210202031,
     4011421232222412411210100410412021,
     3122342224110121142143203020041010,
     2111341241121312021203203220201031] (by decide +kernel)

private theorem batch8_2_3_4 : Covered 8 2 3 4 := by
  unfold Covered
  exact checked
    [2422342210214421401102202120101021,
     4211032201224421432213200120302010,
     2322122120210121141144104020042021,
     2022022224221311342134104020032000,
     222042234111221242140200120141020,
     211341242122312101213203020011031] (by decide +kernel)

private theorem batch8_2_3_5 : Covered 8 2 3 5 := by
  unfold Covered
  exact checked
    [3422412224214221201101201020001021,
     2322122124214121101100100420402021,
     4222402230111221202104204120101020] (by decide +kernel)

private theorem batch8_3_2_3 : Covered 8 3 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [1333333320321231232131313020033022,
       3033313233323121123123312030023022,
       2333333310322131132132313020033012,
       3033313233323121123123312030023012,
       2333323322331332032131311020011022,
       3033323233323221213113311030013012,
       3233233331332132202112310120101022,
       2133333203323131133133213030032012,
       1233233310313131233232323010033021,
       1233213312333232203233213020033020,
       1233233310313131233232323010033011,
       3233213321323232012113313020031022,
       2133133313322132032132312020021022,
       2112323331312033233112320330303001,
       1333333320311232231231323010033021,
       3033313133313112123223322030023021,
       1333333320321231232131313020033011,
       3033313133313112123223322030023011,
       2333323322331331031231321010012021,
       3033323233323221213113311030013011,
       1333233232321232213102210110102022,
       3323302312232321332132311030012022,
       3133313212322332303133210330301011,
       3322332232231233303123210230201002,
       2322332223231233322103310210203002,
       3233213321323232012113313020031021,
       2333313331322332012112312020021021,
       3231032233211233233111230120102012,
       3233133233321021323121313010032022,
       1332303232312331313113213020033012,
       2231213223113232033233310120103022,
       3233333223221231222120311010013022] (by decide +kernel)
  exact checked
    [3133233212323231213110210320301022,
     2333123231322131133130210220201022,
     3132321122313331023223321030012002,
     2133013213323321331133210320303012,
     2333313203312232122213323030031020,
     3122333202312231233323313030031001,
     3122332332332121122120312010023022,
     3233213321313231011213323010032021,
     2133133313312131031232322010022021,
     1323321133212231202332230120103002,
     3233133133311012323221323020031021,
     3233013231221232333133212030022020,
     3132233232112231333102321030012021,
     3233333223221231222120311010013021,
     3133233112313232213210120310302021,
     2333303231211221233133310230202001,
     3211313202322332333122310120103001,
     3332303212322331333132211020013020,
     2122222123113123132330133030031022,
     2122033313213331312122322030023020,
     1021332123233123131332132010022012,
     3333033233323131122123211030012010,
     3332332232322332213110312010023000,
     3331322123210333122211320130103010] (by decide +kernel)

private theorem batch8_3_2_4 : Covered 8 3 2 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [3133323233323221203103310130103022,
       1033323221321332033133310310303012,
       3233313233323121103103310230203012,
       2132103202323131133133313030033012,
       1233033210321321323121310230203022,
       2033033231321231233131210320303022,
       2133223223220331332130311030013022,
       3133333232220231222120311030013022,
       1033133230321321323121313020033012,
       1233113213220331332130312030023012,
       3133323133313212203203320130103021,
       1333303221321232322120210330301022,
       1233203231321332232130210230201022,
       2132103202323131133133313030033011,
       3233203213323132212110210230201022,
       2033033231321231233131210320303021,
       2133223223220331332130311030013021,
       3133333232220231222120311030013021,
       1333233212320331313110213030032011,
       3222202313233123213110310220201022,
       3233033233323231203113210120101022,
       3033013212312321333131212030022022,
       2033013213313221223121213030032022,
       3232213212322332303103311030013020,
       3033023221311321333132211030012012,
       2033033131311232233231120310303021,
       2133223123110332331230321030013021,
       1033033132312132133232120310303011,
       3233303222322022313113313020033000,
       3231203102311332321221321030013021,
       3033123232222032333133210130102020,
       3033013212312321333131212030022021] (by decide +kernel)
  exact checked
    [2033013113323212223221123030031021,
     3133033233320221232131311030011011,
     3033023121321312333232121030011011,
     2121332103233223231330130110102022,
     1333303221321232322120210330301020,
     1233203231321332232130210230201020,
     3131103201322331123133320320302010,
     2133133222322321303102211020013020] (by decide +kernel)

private theorem batch8_3_2_5 : Covered 8 3 2 5 := by
  unfold Covered
  exact checked
    [2333313203323331303103311030012012,
     3232302131332331203202311030013022,
     333313332322032233130212010023002,
     1333203212320231102121313030033022,
     3033023303313131323223321030011021,
     233233323320232132130310120101022,
     2033033302312131233232321030011021,
     1233103232321221203101313020033022,
     222232132213331133300320130103022,
     1033023231321332032132212030021022,
     1321012200322333312133312030023012,
     3033013223323232022121211030011022,
     3322332230232033313103211030011012,
     333323332320332122120310120101021,
     2331323113220233002333211020012012,
     233213321320232312110310320301021,
     132233230320231212113313030031022,
     3133233232321031302101310320301012,
     332123220320131132132312030021022,
     2033233201311321323120210120103022,
     2033312333213321303103210130102012,
     233233323310231131230320110102021,
     122233333330012333322310210201001,
     233213321310231311210320310302021,
     2122133231323031033130313010033011,
     2033133201321222223203213030031020,
     132323220320331312112312030021021,
     133203112310232213213123010032021,
     3021022321333311202333210320301002,
     1033033221321232022123213030031020,
     222003223213221333113331030013010,
     2332202200321231232131313030033000] (by decide +kernel)

private theorem batch8_3_3_3 : Covered 8 3 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [3333333303321321323112102030012022,
       1233333333322331302132300320020102,
       1233023223323231233130300320330102,
       2333223331323021233101201230201022,
       3333333213321321303102302130010112,
       3321013332321233233220300130123020,
       3233213330322332113103303230202000,
       2333333320313231133201300301310221,
       333123123311312313230300230233021,
       1333333310313131233202300301320211,
       3133023123312132123230303330300111,
       3232203231211231233131301020033022,
       3233013113311232213230303330300111,
       2133013232323121233110300220211022,
       3323332332231231202131301010032022,
       1333333220322322333101301230202020,
       3033122232312221233103303330303001,
       2123313312233331032120200310322012,
       3333023221323331133101201310303011,
       3233223322330321333131201020300101,
       1323312313232331302112302010012012,
       3233123223320321333131301020031021,
       3233133233323231032110200210213021,
       2332122230313331323223303010023001,
       2332313232323121103123303010023011,
       3232203231211231233131301020033021,
       2332303221211331323121301020023021,
       2133013232323121233110300220211021,
       3132203213313231212133103020033022,
       1233233230322321323101301330302020,
       3232103223313131122133103020033012,
       1233233230322321323101301330302010] (by decide +kernel)
  exact checked
    [3233213321323232302101201330030120,
     2232232231311231203103303320301002,
     3133333203213121123102102130102012,
     3121202113233223211333303010032022,
     3033122223112212333103303330303001,
     3221102123233123121333303010032012,
     3233133133313232031210100220213011,
     321312123233113322310200310313012,
     2133103222321321313120200330322020,
     2333113210221231213103203330302010,
     3332333232323021133102202130010120,
     1311023333212322223203303320303000,
     2332323223321321303121201010023020,
     2132312212322031323133200330030110,
     3332303212312331312130200130132010,
     2033223212212321312130300330332000,
     1332313213322321303112202010013010] (by decide +kernel)

private theorem batch8_3_3_4 : Covered 8 3 3 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [2033333333323031132110100330312012,
       3333123220323331033110200310313012,
       1033323202333321233221300230103020,
       1333023223321331303131301010032012,
       333133232322131023112202030011022,
       2333103103311312313232302030033021,
       1033023313322132332102302320303020,
       3233313133310232203231101030033011,
       333323223323121103113203010013012,
       2132133220210131123120300320323022,
       2333333201320322333112302030012020,
       3333123220323331033110200310313011,
       3333303103313331122220300230220201,
       1333023223321331303131301010032011,
       3122123201311221203103303320303012,
       3033133233323031232112202010013021,
       3232213230210231233130300120133021,
       2332313220210331323120300120123021,
       333323223323121103113203010013011,
       333313210322322222101301330302010,
       2133323223323021033110300320313020,
       3233203320323232312110200330130120,
       1232233232320331303101301220203020,
       3132123223321031013103103320301012,
       2133103310322132232130200230320120,
       123332102333311332113203020013012,
       1333303221321232033132202020300120,
       1233233201321032323120200320230120,
       2322022320213321323130100130133002,
       2131133120320312323220100130123021,
       332323230321311332103303220203000,
       3332313202312331302131201030032010] (by decide +kernel)
  exact checked
    [2322313203313121103102302220203020,
     1332303233322131023113203020011010,
     3122123201311221203103303320303010] (by decide +kernel)

private theorem batch8_3_3_5 : Covered 8 3 3 5 := by
  unfold Covered
  exact checked
    [2033103203323131132130300330331012,
     2033303233210332123301302030123020,
     333323310320332223101303030310210,
     2333133230320131203110200230211022,
     2333103210210331313130200320333012,
     232213203313121103103203230203022,
     233323210321221013123303020021022,
     232233201311321303101201230203022,
     3133202213313331313130300020033011,
     333233312222232003133300301300101,
     2032023220322121323110200330130122,
     222233212312321313110300020013022,
     2022033231313331303231101030033011,
     332313202312121103102202330303021,
     233123230323221033121301020021021,
     1033023221323022332112302030012020,
     2133032233323131133130100020031012,
     2133223220221331313130300020033020,
     3033333213213021023112102030012012,
     233213321320232032131201030300120,
     3322203301313321302110300320311012,
     1033033221321232303102202320030120,
     3033223221222331323110200030012020,
     231233101321312303201101230203021,
     2333323223321011002133303020032000,
     2111203322313032033233200320302000,
     2032023220322121323110200330130120,
     222233212312321313110300020013020] (by decide +kernel)

private theorem batch8_4_2_3 : Covered 8 4 2 3 := by
  unfold Covered
  exact checked
    [243123222421221224121411040013013,
     2042124121411232223112430140102013,
     243123222421221224121411040013003,
     2244024222212141211312432040022002,
     2042124122412121124321430140102012,
     243124322422142123211412040023000,
     243123222421221224121411040013012,
     1232214112432231124120420140102012,
     242122122411213224321431040012002,
     1233113112212121223402240240202013,
     1212114321421233104122432010024011,
     2041114321332112224312421010014011,
     1232124312212131214302422040022010,
     2122114222212143223102430130104010,
     2131124312320242214312210220204000] (by decide +kernel)

private theorem batch8_4_2_4 : Covered 8 4 2 4 := by
  unfold Covered
  exact checked
    [2243024322211241214120422020023003,
     2144214312420221224120310130102013,
     2042024211312242214312430240204000,
     2144214312420221224120310130102003,
     234213422322142103121210240201013,
     1233113402422232214110410220201013,
     234213422322142103121210240201003,
     2244224412420221214101131020100302,
     1243024221432041224222132010022002,
     2144214312420221224120310130102012,
     2144014221212241022321131040013012,
     2144214312420221224120310130102002,
     232213222312121103421140220204013,
     1241024320412142224312321010013011,
     232213222312121103421140220204003,
     2041214222431232124102431010013001,
     243224322422042212112311020013010,
     232122112422131224320421030014010,
     243224322422042212112311020013000,
     1143214201322121123110422030024010] (by decide +kernel)

private theorem batch8_4_2_5 : Covered 8 4 2 5 := by
  unfold Covered
  exact checked
    [2143013212422042224120312010024013,
     2044204302421221224121311030012013,
     2143013212422042224120312010024003,
     2043124321421032202112411010014013,
     2242214402312241203120322020023003,
     1021224302412141104312320220203013,
     2142023102432021223122430120104003,
     231124221311034102122340220204003,
     2142012112412041224320232030024012,
     2044204302421221224121311030012012,
     2143013212422042224120312010024002,
     2042124221411021201312431030014012,
     2131023202242014222422320110103013,
     234223212212134101410320210202013,
     2134204122210221223202321030014003,
     2134223212211014023410320210202003,
     1242204302430232214112212030022010,
     2144114322412221013300322020022010,
     2141023212210243124220430220203000,
     2243214212320242104101312030022000] (by decide +kernel)

private theorem batch8_4_3_3 : Covered 8 4 3 3 := by
  unfold Covered
  exact checked
    [2143124312420221223121401020021013,
     1042214211411231213102402230202013,
     2143124312420221223121401020021003,
     242214222412113124320401002210112,
     1031113421311224212420100230222013,
     242214222412113124320401002210102,
     2143223201422231124310400220212010,
     1244114322412031123220100130210211,
     2144224311411031213210100230120211] (by decide +kernel)

private theorem batch8_4_3_4 : Covered 8 4 3 4 := by
  unfold Covered
  exact checked
    [1042023221422231224102400203220103,
     243223221420231224110402120200103,
     243204322422232224210400140110100,
     2043124221422131024111201030011013,
     2233223202210114121422302020024003,
     232222421340221223110302140200103,
     2142104212412021214302400101120312,
     2144214212410123101302102240202002,
     243214322412131023210402110200211,
     143224302312132121201101240204011,
     1243204322412031123201402010210201,
     243114301311232211202102140104011] (by decide +kernel)

private theorem batch8_4_3_5 : Covered 8 4 3 5 := by
  unfold Covered
  exact checked
    [2043024302421221223120400120121013,
     2243204202320141124122202030021003,
     2043214212412031012122302020024003,
     1044114310320242224120400130210210,
     1242204222412013024321400102200112,
     2221123201442142124320300230004010,
     221102322411242014302102240204002,
     242104201411221214302101040120312,
     2231024310422043223212202020014010,
     1043224312312032021210100240214011,
     244224112311212213200400230203001,
     143104320312112124210100230214011] (by decide +kernel)

private theorem batch9_2_2_3 : Covered 9 2 2 3 := by
  unfold Covered
  exact checked
    [41115412421232222512511210125020051021,
     43221021452151212321322121110420401041,
     41222422452215213011522121210510501020,
     45225322232130214521522121110420401000] (by decide +kernel)

private theorem batch9_2_2_4 : Covered 9 2 2 4 := by
  unfold Covered
  exact checked
    [4222121052152213421432132111020011041,
     5225422342141210521532132111020011010] (by decide +kernel)

private theorem batch9_2_2_5 : Covered 9 2 2 5 := by
  unfold Covered
  exact checked
    [52110512531243223012021221120120101031,
     52223522502220214111032132211010011030] (by decide +kernel)

private theorem batch9_2_3_3 : Covered 9 2 3 3 := by
  unfold Covered
  exact checked
    [45221221352153213211202151201010052031,
     23212111322143221021412154204010052041,
     42115412451251120512352212102010012021,
     12223522132132212521012145105020041030] (by decide +kernel)

private theorem batch9_2_3_4 : Covered 9 2 3 4 := by
  unfold Covered
  exact checked
    [4223421432132112121022115205020011041,
     23224022242143213021122150100120151040] (by decide +kernel)

private theorem batch9_2_3_5 : Covered 9 2 3 5 := by
  unfold Covered
  exact checked
    [40214311502204213121232102201020211041,
     42115322301204124012131210200210211041] (by decide +kernel)

private theorem batch9_3_2_3 : Covered 9 3 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [34334232403214324431422124311020013022,
       24330432433231324421433134311030012012,
       24334333343243323332023121311030011031,
       34334333233234324132123101212020021032,
       12332433423124314431013213323030032021,
       32332333133232322432413104211020011032,
       34332432413204324231242144211030012022,
       42333232233210321321342141314020043032,
       32334232243210321421432131313020033032,
       34332333413220322121133132310430402031,
       31332132123240324221232134313020033032,
       31332333143220322421433132310130102031,
       31324332422241214431143103330430403011,
       42223223232310231331343141214030042032,
       43214422442231231421313102330330303012,
       34334333233234324132123101212020021031,
       44223422442212333323033132310210203002,
       32332333133232322432413104211020011031,
       13330432423214314431422121310420403022,
       23334432443241320431412113310310303012,
       13330332323242212131133134310420403032,
       14334132103234314431422123310230202022,
       43334133313214320421423123310310302012,
       34324332123142212421043321310130103022,
       42333433033232322132143141214030042030,
       42331232213214224421033134310410403022,
       21334332323223320321313114310410402032,
       32334333213140314112133234320230201031,
       13332432413214320421433132310210202022,
       31332333143120312412433232320130101031,
       32334132423224324121143140214010042022,
       43321331242240313432443334311010013011] (by decide +kernel)
  exact checked
    [1333331341144312422413214320330303011,
     14334131103134324432421223320230201021,
     23233423402312334421431133212030022002,
     43333433433231321032122121214020043010,
     41334432342242321031422121314010043021,
     21333432423224320421413113310310302031,
     21334332323223320321313114310410402031,
     14333032443241321332232132214020043010,
     41332332343243320321313112310210202031,
     42112231303244211233433214321020013021,
     43332432443220211421433132311010012032,
     44334132043242324221233134311030012020,
     21330332432131311431432134214030042012,
     32332333433232322132143101214020041030,
     14333132133230323221243143310230202030,
     32332333133232322432413104211020011030,
     41113222211212124431403344330430403021,
     42331231213114114412033234320420403021,
     21224232043143313431243243310310303001,
     44211021342341231413421323232010022022,
     31332132123240324221232134313020033030,
     24234323302312214421421121311030012022,
     40324322232144332111322144334020043000,
     34320332123232212431413113214030042030,
     34324332322223323232141140314010043000,
     34321332343243321021423121314010042010,
     23320232413221211331343142213030032030,
     2322132142243313231243144210120103020] (by decide +kernel)

private theorem batch9_3_2_4 : Covered 9 3 2 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [32332432433230321232102141310430401032,
       34334333033234324232203112210120101032,
       21331332323220324132402134310330301032,
       32332333033232322432403114210120101032,
       43334433413313310312323220321010013011,
       30331432233232322422142101314030041032,
       30334333023241324221233134311030012031,
       21334332043240323131143143213020032012,
       30332333043221322421433132311030012031,
       24313231143243312032413202321020012022,
       43221423032331232133442104310410402012,
       34334333033234324232203112210120101031,
       44223422442220333323133130311010013012,
       30234321342214214123042331312030023012,
       21332432433231322021033132311030012031,
       30334432443242321431422120311010013022,
       24334232213234314431402103311030012022,
       43331332323202212431433130311020013032,
       41330132133234322031433132310420401012,
       14334033423220321432233132311020013020,
       32330432433234321421423120311010012032,
       30334333023141314212233234321030011031,
       23330432423224321421433130311010012022,
       30332333043121312412433232321030011031,
       21211032413234331221043243333030033010,
       21332332043203223232143141310420403030,
       24334231213134324432401203321030011021,
       34221023203343313121143144210320303012,
       44334433433310220332212112210320303010,
       43333132103244324022123121310330302010,
       32330432433234321421423120311010012031,
       10320332323214214431422121314030043021] (by decide +kernel)
  exact checked
    [42330332343243321321323120311010012031,
     42334433102224324032312113212020023020,
     13323232243240320331323121311020011031,
     32332432433230321232102141310430401030,
     42334033123220324131132134210430402020,
     21331332323220324132402134310330301030,
     32332333033232322132103141210420401030,
     34334233333230222231211101211020011032,
     32330431433134311412423220321020011031,
     13114033023233213222443324320420403000,
     21330431423124313412413210323020031021,
     30220223123333213411423124214020043002,
     24310232433132312032413214321020012020,
     43330432422223323232141104214030041000,
     12334232243241321432042140210310301020,
     14331232022221320321343143313020031030,
     44333433433203223432202121112010022000,
     42334432123204222331313102211020011020] (by decide +kernel)

private theorem batch9_3_2_5 : Covered 9 3 2 5 := by
  unfold Covered
  exact checked
    [32332032033234321232142101314030041032,
     21331032023223324132432104313030031032,
     34334133013210322332323103210210202032,
     3334332343221322421402102310120103032,
     2333232233214321321302101310420403032,
     30330333323214324332122101310210203031,
     2314021133324214422442202231030013022,
     24334032023223321432132101313030031031,
     40334433433303322122232130310220201001,
     31334232043210310431422121314030042022,
     21334133313333323022443100214010041012,
     1332132143240323231043143312020021022,
     34332032023224224031143144210130101022,
     32224131333244313033043304311030011011,
     41330132103224320421433132310210202022,
     31220323302324331421403141210430401012,
     4221323233340310121143144213020033012,
     4334033043242322132232132210120103020,
     10331232322224324132003144314010041021,
     20331232243230323421413110210330301031,
     34324032013223322121133130310230201031,
     32332032033234321232142101314030041030,
     30333333323302322032141144214020042000,
     41330232443242221331303101310220203020,
     40313222043143323432143140311010013011,
     2333232233241324321302104310120103030,
     42222323133344214011033130210220203002,
     23334332343202322032402141114010042000,
     30321332423232212031043143210130102030,
     10331332203231323421402123212010023030] (by decide +kernel)

private theorem batch9_3_3_3 : Covered 9 3 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [44220431443244323233413101102030123022,
       21331432433201323431443140300320430112,
       23331432443243323431403113200130030112,
       43323432423224321431403121301010023022,
       12332433423124314431033231301030300221,
       41334132233234320431423110300210212022,
       42333433433230321432442102302130102030,
       42334432433234320231213113303030011031,
       32333332343243320231213114304030011031,
       41333031433123323132123244300430040111,
       41334431423124310132133232302030032021,
       24320332323243313131142112302030012032,
       42213222242114334431043314304030013021,
       4332322313244314431443103303120103011,
       23224223242331230131132140300310343032,
       43323432423224321431403121301010023021,
       33321032432214214231213134304020033012,
       41334132233234320431423110300210212021,
       44334433143243222421403112202010013021,
       24224432343203314332313101101430403011,
       43332022413233313431433114304020012011,
       42334332343224321421403102302120010121,
       43331222233234320231242130300410433001,
       34333433433231321431402102202120010111,
       32334432413242312431402114304010012022,
       14320232122124314331313144304030042022,
       21330332433131311431442143203030042012,
       34332333403221321431412120200330323030,
       44334433413330323221232101301330302010,
       31332333103224324131142120200330323030,
       31334232443202212131143144204020041022,
       21331432423223320132343103204030430130] (by decide +kernel)
  exact checked
    [33333233023114222431441230304330041001,
     32332333433232322132402114300120040130,
     13222433243322333312403104304310301001,
     32332333133232322032142101304020410130,
     42233233212304214421442141301020041022,
     14233123213304214421432134304020031012,
     31232133142334314021432140100320342012,
     24330332343214214331323112102030012031,
     31332132123204323421433102202320303030,
     34333232243240321221212143303020043000,
     44223233123124314421402141301010042022,
     43224421432120134213213334204030031002,
     24334323042143213421413113303020011012,
     30333332322241114431243224204030023000,
     24213421402134134223133320100320323002,
     34333433433231320221212101101430402010,
     43331331323110124212213244304020041031,
     24333232233241320121143130200410432030,
     23334232243231324021342101201330030130,
     43323132403242212121143140200330343010,
     33321032432214214231213134304020033010,
     41311431423143123212043202202130103021] (by decide +kernel)

private theorem batch9_3_3_4 : Covered 9 3 3 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [32332432403212324131102140100430443022,
       43323432403204322431413102302110103022,
       32312131043331122033133244300430403021,
       42334232033234321431403121301010022022,
       3330232233234314131132112302030012032,
       43334432403204322331313110300230211031,
       41334431243130320132133202302410403021,
       42334431403104313232213210300330312021,
       14333133133304324331303124204010022011,
       34331433043143311232203231303001010211,
       14333022023244314431443110300220213021,
       43323432403204322431413102302110103021,
       43220423402332231231232101301310303032,
       42334232033234321431403121301010022021,
       34234123132332312021033112202030012032,
       34220432403244324231143120302101013021,
       40334332343204322421413110300220120121,
       43332022033234323131433110300420140111,
       34333433433230321221202110100430412011,
       30333432403214314331312112202020013011,
       32332132023241211431403140100420443022,
       34330333423201321431412102202330303030,
       23334132432130310121143104304330302012,
       32330333213204324231242101201330303030,
       30333432423223313121103112202010013032,
       32332432433230321232043110204130400130,
       24323212403143124133023110304130043021,
       21334232243243323031032140200130143020,
       32332333033232322132042110304120400130,
       44334233343323320121102120200320323000,
       24230223323314214421402104304120101022,
       4332332343214214331303110100230212031] (by decide +kernel)
  exact checked
    [32330232203214323421433110200320313030,
     4330332343241322321322140300120143010,
     42220223142334314121033112302020011022,
     40224421402131134313323304204130101012,
     4324211333244313022313310300420413010,
     41214311042324334113102330200320331012,
     34333433433230321221202110100430412010,
     42334032023213213221213110300430412020,
     34330332303242321221243101201410402030,
     3311312212231123431403140300430443011,
     23330232203231324121133104204310302030,
     24314031013131121432231224204030023021,
     42330231143134124132031212102030012021] (by decide +kernel)

private theorem batch9_3_3_5 : Covered 9 3 3 5 := by
  unfold Covered
  exact checked
    [30332432443240322021123110100430413022,
     14323033213123334112423130300030033031,
     2330232343240322131322110300330130132,
     23314232211214323131033340300430003031,
     2331332411242313432213100300330303031,
     10334133143330320431433120200310322011,
     30224323342302231231202141301010043032,
     44322132042220210331323140300120143022,
     2330232343240322131322110300330130131,
     42214033322221214132143104300030403021,
     4332322343240321331302141301010043011,
     40334033043242321321322112102030012021,
     32331032403102312431442140200130142022,
     44334433423301320321302112302030012020,
     42330233143200322331323141301020042020,
     34311422033300334412233102302410403001,
     34331022423100123433333340102430021001,
     43334133043243320221202131301030032010,
     41333022023202212131143144304030041021,
     2333232233214320421403113203020013030,
     40334332303201322321322104304120103010,
     34334023242140210421413110300220211022,
     41214011342324334113132303203020001012,
     40334033043242321321322112102030012020,
     30334332343202324121042112202030100130,
     44322132042220210331323140300120143020,
     20310331313141121032241220200330323031] (by decide +kernel)

private theorem batch9_4_2_3 : Covered 9 4 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [21433243024223423341313113410320304023,
       13442344304333322321322122413030034003,
       21433243024223423341313113410320304013,
       32440343233212423141132133410230204013,
       32442344334433431332313103210110102013,
       12433143014213423341323123410320304013,
       31442143024333423342334222410130104010,
       31440343133221423241232133410130104013,
       1431342324221323341314113412040023013,
       23430343134232423141122123313040033023,
       31442333214212422232304133310340301023,
       23430343134232423141122123313040033013,
       21443233314213423332204122310240201023,
       12422343203233413244334431431020013020,
       32443344324331322342023121211030011023,
       23442244234321323242033131211030011023,
       32441333124221421132304133310340301013,
       31442333212120422231334312410140102023,
       21433243024223423341313113410320304022,
       2432343134232321221233131413040033023,
       21423242024323433341312113410330304012,
       3343234123223421321324121312030024023,
       33343234233431343142133101213020031013,
       12433143014213423341323123410320304012,
       31341034234232422221233132310330304003,
       2432343134232321221233131413040033003,
       23343234213420421331323121210140102023,
       33433143334203423231213113413040032012,
       31442333214212422232304133310340301022,
       23430343134232423141122123313040033012,
       21443233314213423332204122310240201022,
       12442243233313423332014113213040031022] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [32443344324331322342023121211030011022,
       10421343214233312243233331430240202020,
       31431343324332322142104131210340301012,
       31443344314332321342013112212030021012,
       23321344323233431041334331410340301011,
       30442243233333313141311213420240204021,
       31433242303213442342224113433020033010,
       31442243233333313041124221423010034011,
       2323142324333413221234113430120103023,
       12432143234231321332024123213040031023,
       13433143324221321232034132212040021023,
       31442243233333313041124221423010034001,
       31443043224123313231124221420340303001,
       12442324333223320331323433210310303003,
       12413131304332122332214323443030034021,
       23332234324433423132133101210310302013,
       32322131231213412043314332440240203021,
       33433333234323313041134231420240201001,
       31222044133311322241333233433040034010,
       13343134323221421242033132212030021023,
       32441322124321431123304133210340301012,
       31321332123423243224013112412030021023,
       23443043122222423331333133313030034001,
       2432343134132311212233231423040033021,
       31410341324223322232233323430110104021,
       3433243124223321321323121412040023021,
       3433331333133411332324221421040013011,
       31431343324330312142134232120230201021,
       3432142133232422132124233312040023020,
       2432343134132311212233231423040033001,
       23433243214320311342324221120130101021,
       32442242232233323131033133411030011023] (by decide +kernel)
  exact checked
    [23211244134301433221333222420330304020,
     32222224234433343131033133211030011013,
     23210143124313443342322122320230204020,
     23243134133432140321233232310310302003,
     31343332322222423241214103310110103023,
     21322234234433242321312102310110103023,
     2433341311123421232112131320330304013,
     32343332312211423141124103310210203013,
     32113042224123443321313333233020034002,
     23442242132103413223212313130310304022,
     20431343333223323342232132410140103010,
     32443342122102412323312312130210204022,
     32433233333232322042134131410340302000,
     12422142234131211321024323133040033022,
     33443343324330322342123121210130102010,
     23442242132103413223212313130310304002,
     12420321214313133244322333411020011012] (by decide +kernel)

private theorem batch9_4_2_4 : Covered 9 4 2 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [23441343334233423321304103310140103013,
       32442344334433430332303113211010012013,
       12432342304202323341324123410140103023,
       22442344214330420132134233410240203020,
       13443243214310423132334103413020031013,
       23442143134312420142022123310310304023,
       32413242214323413341034210430220203003,
       12432342304202323341324123410140103003,
       23443343334331321331304101213020034013,
       32443043334433412132024223431030012020,
       32443344324330322342123120210130101023,
       23442244234320323242133130210130101023,
       1422121133133433231124320420340304023,
       2432043213213421231232131410340304023,
       3422131132132311042224331432040024023,
       23413143022131441242334330311020013013,
       33333034234410423141132133310330302013,
       13333323234432442341304202410310302002,
       10432321223112330143322133420340304023,
       23313042323323431044333132210240202003,
       13443243214310423132334103413020031012,
       32443142124213410141031332230230204022,
       23411043324233413241034221432030022002,
       11411321312133322034214402340330303013,
       33412132133103433121324220430340304022,
       20442143233231321242333103413040031022,
       32443344324330322342123120210130101022,
       23442244234320323242133130210130101022,
       32311331124333432121014220423040034022,
       3433043313212421331322121410240204022,
       3423143132110422131323122432040024022,
       32443344324330322342123120210130101002] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [32433043134230323231214113213020034023,
       13443343233230320142124233410230204020,
       13443343323322322321304102210340302003,
       23413341123230423243322103431020013013,
       13431332324223421321303101413040033013,
       13443144014313430231233232120310304011,
       31431243224232223321303103410230204003,
       13123244234403411031313232432040023001,
       32323032133430243221213113413040033023,
       23332232304132223332104433310340301003,
       31432332313132322044224310413010034021,
       23323343104130443232214321310240201021,
       13321324323423341341302101313030032013,
       3423042312312431321323121410240204022,
       21233142322310411313034122420240204022,
       32443344324230212341122320130120103002,
       23433343233112410142131230320330304021,
       33433343304331322342212110312010024021,
       21332231134303423042314333423020032010,
       31432342323220320242223233411040013020,
       32442343334332412031013213323010032001,
       20440143133333322321322122411040013021,
       23433043333132412341213210320240202001,
       33430243214213323232134130410130101011,
       32343334203232420331334131210110102023,
       23340234134233321321332101410310303013,
       30343332322222423241204113311010013023,
       20322234234433242321302112311010013023,
       32432043333233423032124121413020034000,
       23332232022121213334311403141020014023,
       2323321313123310324322421141030014013,
       30323331321122213224202413341040013003] (by decide +kernel)
  exact checked
    [32423042134130213223214313133010034022,
     32420342321333431221234330410120101022,
     31423042234130213123124323133010034012,
     33443343304331320342123121212030022010,
     33443344334203213121211302131020013012,
     33443343304332320342213112211030012010,
     31432343034321320332232132411040012010,
     31212242034321323232133120440330304000] (by decide +kernel)

private theorem batch9_4_2_5 : Covered 9 4 2 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [30441343033220423241232133411030014023,
       32440344024301323121123123410320304023,
       30442343033210423141132133412030024013,
       23440244034301322121133132410220204023,
       30443243204323421242132130311010014023,
       32443243303201421342304123412010023003,
       3442043124323423142024121211030011023,
       21210344014220321341323133430330304023,
       13321243014203413331304123433040032013,
       31423342223113422033004313440340304010,
       20212333304421422231024133431040012023,
       13433143304420413241024223420320301002,
       30213133114332423331104403410220204013,
       23443244134203213241102301430210204002,
       33443233034231420341333130410120104012,
       32440344024201213113122323430310304022,
       30441342032320433241233133411020014012,
       23440244034301322121133132410220204022,
       30443242204223411241131330231030014022,
       31440344014202233231212113410330304012,
       22432333033231422341303102411040012003,
       13412121203201423343034432313040033022,
       12433041333123431332014203410320304012,
       3443343014220322121134132310330304012,
       20212333334321422231024130440120104022,
       23442343203203423242013113313040031002,
       12432143233230423231202103411040014022,
       13440342324311412043323203332030022000,
       21441043314303423332303133213010032013,
       32313244024303212041334213320130102023,
       31440043033333313241321223421040014011,
       10440343324302322321333132210220204003] (by decide +kernel)
  exact checked
    [13433043303232422342133130211010014013,
     32323044231203443043213113411030014011,
     32431332313210420341323120411020014013,
     3443143024332312041134231320330301021,
     31310244124100433212234231433030033021,
     3443243014331311041234232320330301011,
     32420344134121432312213100430230203021,
     23442342202103413241012313233040033002,
     1343332313331412342103103212020024013,
     32341342314210320331324120311020013013,
     30330131134132223343014333423040031011,
     21433233304233322131104102410340302021,
     33433233023121413242203203421040011021,
     31432333204122313132104203420240201021,
     12433032033202313244334221411030011021,
     23433343304312122032334301120240201001,
     22432333033231422341303102411040012001,
     31410042133120441243234333320320302020,
     32323024033423342341303112210120101023,
     10441343214300423241233133323020032010,
     32343042033223322321303112410140101013,
     2422132123220423131133130413010034023,
     31343042033213321321303121410240201013,
     32442143233233423032013110412020024000,
     33423243312130422341034320131020011022,
     33412043322303133244132102421010012022,
     31213342201303433243304223410110102012,
     3131321024232232043324433410120101012,
     33442343324203323342103101312030022000,
     32431333004201221132323123413040034010,
     32421321312110410343322320431010014012] (by decide +kernel)

private theorem batch9_4_3_3 : Covered 9 4 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [12442343233232420341333133203040031003,
       32443343324321420121134132302020031023,
       33443344234321320121133132402020031013,
       23442243234331420121124123303020021023,
       32442343133233420241213113203040100123,
       32312344233122410342333210400320314003,
       33433143134301421342224132402040300210,
       31443343314312420221234131301020031013,
       31443243214303423132224113403040100210,
       12422342334103411323314320403240300122,
       21442243134231420231233130303320300123,
       23433043334232423221213131101030034013,
       31443343124221420331323120302220200123,
       23433043134233321321324112102030014023,
       31442344214201211341324320203001230322,
       21443244314201211241234330202001320322,
       12441143234232420131133130303320300113,
       12442243134232321221203131400330010123,
       23343034333232323221214131101040033023,
       21332234133231320241234130403320300123,
       23343034333232323221214131101040033013,
       31333334123221320341324120402220200123,
       23343034133233421321323112102040013023,
       13343034333231323121124132102040033013,
       23343034133233421321323112102040013013,
       20332234314212412341312103303030330203,
       12332234133232421221204131300340010123,
       23332232232213443321034133303040031003,
       3323332124432412321333130300220234003,
       1432343213113412312324203303240204021,
       23443343134130312332324202302140010111,
       12342334104233321321313103403310302013] (by decide +kernel)
  exact checked
    [32441312311233312043324330300240234001,
     13422241023123443142334330302001233001,
     23333331314130443112134220402230024001,
     31443344314332311341203201301210020211,
     23423042334132413213212331301020034022,
     12432343034132313142133202102330304021,
     23423042334332433231212131101020034012,
     31443342124121410323322320202210200322,
     23423042134333231331324112102020014022,
     13423042334131413113122332302020034012,
     23423042134133211313324312302020014012,
     12432343034132313142133202102330304001,
     21321212204313413241334313300140303011,
     31433243034232323221234131301040032020,
     31411321234422430332134203202030323020,
     31433243034232323221234131301040032010,
     31322121034233431231324323403040022010,
     33431221212131420343134203303040333010,
     12432143234231321332304102402320030120,
     20323231233131212324311410200230120423,
     13421321314103322344224303203230203000,
     30321331313112213124121420200330230413] (by decide +kernel)

private theorem batch9_4_3_4 : Covered 9 4 3 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [20443043134233313141132103400303330213,
       32442343033233420321314112402030011023,
       3433243234202322141324110403002130123,
       32432143334230420342224131301040034010,
       12442343134232412031032131401020033023,
       31441343033233420321324121401030021013,
       31441243324221411031022123403020023023,
       3433143134201321241314120403002230113,
       2423042334132212341314310400340130322,
       3433143234233320131124123203040200123,
       30442344312103412323324320402102100122,
       20443244212102413223234330403102100122,
       13433243214203413231202113303040012023,
       3433243134233320231214113203040100113,
       23433143124203413131102123303040022013,
       21431332313202412131104103403040330213,
       3343134024232212141133133303030300223,
       3343134233233420141123123203030200123,
       3343234014231211241233133303030300213,
       23343134033233420321323102102140103013,
       13343234213203313241202113403030012023,
       3343234133233420241213113203030100113,
       12342334313202312341302112402030012023,
       23333334203203422321314102301040120103,
       10440243314113413312333203303230204021,
       2342334014233321341312103203030330113,
       32341244033232420221233133203030300103,
       31442343324301421042333102202230202020,
       13423343024331421041214103303230201021,
       23211241333231410342204302203030233003,
       1431341234222433242304110100230213021,
       32443344324330312341013212302010100201] (by decide +kernel)
  exact checked
    [3423142022332312121134133403040300322,
     3423142234333230121124123303040200122,
     3423242012131131223234333403040300112,
     3423142234133210123124323103040200312,
     13423242214103433223201313203040011022,
     3423242134133210223214313103040100312,
     23423142124303413121103123203040023012,
     30430343324331311232211220400340321001,
     33323032233133211314302402302110104023,
     32211343334330422321033231400340103010,
     31322331323120213224201401201330030423,
     23320231134433342021232123100220303003,
     33323332132130312014121431201040033013,
     23141234033131343321203202102320302003,
     30323231322123311024212403303210204003,
     30441043233233421231212113203030014010] (by decide +kernel)

private theorem batch9_4_3_5 : Covered 9 4 3 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [30443343304302421221234130300120131023,
       3442141324113310042134303023002330313,
       30443343304302421221234130300120131013,
       30440343314301321342224132402040300210,
       30440243134232322041122131401010033023,
       13433043214202412321304103403120103013,
       1432043324221320341312112402040011023,
       2440043234232423131332110300330311023,
       32440344024212212341304301203101030322,
       2440043234232423131332110300330311013,
       2442243304213320341323110200210213023,
       3440242234220411241314310100320130322,
       3443233333231421342223120100040021003,
       31431043034232320221214112402030011023,
       2330034233232323141332110400340311023,
       3340144303223323331323103402020230103,
       1330034133231323241332120400340321013,
       2332234303213420331324110200210214023,
       30343032033213313321314101301240204013,
       3333334103221420131134120200310324013,
       31341034033232420221213112302040011023,
       13323332204431311021034130400320333013,
       32122312304330443331014303403130104011,
       32410333314433313212234201401040003011,
       2323231024323311044332103203220204003,
       2433332234203313231202110400320314003,
       30443344304331310341123220300110210211,
       2221231233131342232314110400140002023,
       10430343033132413142133223403030200121,
       21432342124332421033334130100310003021,
       20430343033131413242233213403030100111,
       21432342334132421243103300303010031011] (by decide +kernel)
  exact checked
    [30420143122320231341312130400340330112,
     3443222332331431343222120100040021002,
     3332112233131410043124220403230034001,
     13422332034431411321004323203030023020,
     20430243034232322332314110400320130120,
     13322342324123210344004301303030132010,
     3112332002133311244223432302020032003,
     2323134031410343321233132200320201003,
     10430143034231321332324120400320230110,
     31322334123431240211223101201020001023] (by decide +kernel)

private theorem batch9_5_2_3 : Covered 9 5 2 3 := by
  unfold Covered
  exact checked
    [21552253104221321151123121410240202014,
     12551153204212322251213112410140102014,
     2531252215112312221122421541050013013,
     1532152125121311121212412542050023013,
     21541252215222212041125321432010024002,
     21212251014322552252124121421040100302] (by decide +kernel)

private theorem batch9_5_2_4 : Covered 9 5 2 4 := by
  unfold Covered
  exact checked
    [22532253224302422152125120410120101004,
     12322221025112432152204122530140105004,
     21551154203201422251212112311040013014,
     22432243225312522042024121511020011004,
     2412221214212532051123222430150104004,
     21441143205201322241212112511030015014,
     21540254205212512241121321231020014012,
     22540243123222431053112121520250204000,
     21540254205212512241121321231020014002] (by decide +kernel)

private theorem batch9_5_2_5 : Covered 9 5 2 5 := by
  unfold Covered
  exact checked
    [2542243215321321052225120210240201004,
     22530232024322212141205212510150104004,
     21432151125110532221203201540240202004,
     2432235214521521042224120210230201004,
     22150221124521352242204102320140103004,
     1432132124521451042221520212010023004,
     20540252205222212141211312430250204002,
     22422242113120552242225400531030013000,
     2232151205312421251114102540140102012] (by decide +kernel)

private theorem batch9_5_3_3 : Covered 9 5 3 3 := by
  unfold Covered
  exact checked
    [12421132213112312215204501402102020514,
     21422232123521351151104102401202010114,
     22512114125321211234015220022050223003,
     21541053225222422242113102502140010300] (by decide +kernel)

private theorem batch9_5_3_4 : Covered 9 5 3 4 := by
  unfold Covered
  exact checked
    [22430232122521450121124102032205200104,
     21421242123122252035021510100130114014,
     21430252205222321141215410500250120300,
     21540151105312241252123120300210222013,
     12322252122121511054013420300250221003,
     12312154125201511224105320300210222003] (by decide +kernel)

private theorem batch9_5_3_5 : Covered 9 5 3 5 := by
  unfold Covered
  exact checked
    [2432232204220252241215110500230120104,
     12552241013220422054115302501202010310,
     12520255223111422132215300501040014010,
     10532032015221211234211402502210205013,
     22530232205212512221015402032101100403,
     10532032015221211234211402502210205003] (by decide +kernel)

private theorem batch10_2_2_3 : Covered 10 2 2 3 := by
  unfold Covered
  exact checked
    [132262221421541146210321322121216020061040] (by decide +kernel)

private theorem batch10_2_2_4 : Covered 10 2 2 4 := by
  unfold Covered
  exact checked
    [242203222521651150211421432132210120101050] (by decide +kernel)

private theorem batch10_2_2_5 : Covered 10 2 2 5 := by
  unfold Covered
  exact checked
    [] (by decide +kernel)

private theorem batch10_2_3_3 : Covered 10 2 3 3 := by
  unfold Covered
  exact checked
    [652154216411432153113221012262102020600201] (by decide +kernel)

private theorem batch10_2_3_4 : Covered 10 2 3 4 := by
  unfold Covered
  exact checked
    [62165210511542164114321212203103220020201] (by decide +kernel)

private theorem batch10_2_3_5 : Covered 10 2 3 5 := by
  unfold Covered
  exact checked
    [] (by decide +kernel)

private theorem batch10_3_2_3 : Covered 10 3 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [453355335533353253323222022121211020011032,
       323340315522453214315522523224321010013022,
       353345335433453254324222022121211020011022,
       343345333332253212322322513110210520501032,
       143325325032433232223531543143212020023002,
       343354324032153225325331323125211020013041,
       552205235223142334331231252151210430402022,
       233343323032143254324231253154211020013041,
       523355331532523220324321313114210330302031,
       453354333532543242321332213110210220201021,
       453353335332353225320521523121211020011032,
       253334330332353242322132452154310120103040,
       323345335532123224324131152150214010042022,
       213314324532023224324132353153310520503020,
       533305333532513234214121123123312030023031,
       453323320532512213213531523121215030052032,
       253335225132053224314531543142311030012021,
       552141315421203353223123152143234030043012,
       233331320432453254214521533135211030012012,
       512221231323353355232431433130210220201032,
       543354324132253235220231212115310510503021,
       433313323532013221224431451155315030052011,
       533343323132252254324531512110310430401011,
       543341332322543243320321313115315020051011,
       313341321532523234322431433130212010022041,
       433355335532253205215331323121211020011032,
       543325114333443353325521153230321020013010,
       343351335532243212312521502141310420401022,
       513255212532423254114121023314310330303022,
       53254324132212115315431433132310220203022,
       343354324032153225325331323125211020013040,
       353324334432412252312531512110210520501022] (by decide +kernel)
  exact checked
    [233343323032143254324231253154211020013040,
     523355331532523220324321313114210330302030,
     323334314031123125325432433232121010013041,
     543334314331351155310132212215325030052011,
     452355235223433342312121052154211020011022,
     322215234323342314310531522121210410403042,
     403325324321212135211431413252315030053021,
     543321215022333131111221433355232020022032,
     502353311511252212212121353143330520503032,
     553221115433253153220332343252310420403000,
     533325324111553230325332423124210430402000,
     353251322532052152312121143143313020031032,
     513355325322303224314131133132212020023030,
     423313315431453115120312323221320520501041,
     543324310531553131221512523221120410403021,
     433323313231453152111522503245120430402001,
     433303324432432231321531251151215030052010,
     513321321332352255322421432130310230201030] (by decide +kernel)

private theorem batch10_3_2_4 : Covered 10 3 2 4 := by
  unfold Covered
  exact checked
    [453335325332322225320232513105211030011032,
     323324324032533235321232013115215020051032,
     123305325232233241321432042143213030031042,
     552215235323202340332331352152211030012032,
     533355332532533231324021023124211030012031,
     122205235223232341231423043143313020031042,
     503303324532213254314321323125211030012042,
     203334335332303242322132512115314020043040,
     243352322132433205323431412110313010032042,
     433353323532013225220221212115315030051032,
     532352231423452325215331302102311030012032,
     433351331032202231325531541144313020033011,
     503303324532213254314321323125211030012041,
     53335323533242142211332252250321020013030,
     53143325132242235325431412110310330303011,
     343353323032523215315221253150210130101032,
     353305325232143212212031453151314010042022,
     153254324232022125315431433130311020013022,
     453313322532252150310521532132311020013032,
     533355332532533231324021023124211030012030,
     543314331231553152112131403204320320302021,
     552142220423551125215221402313331030013022,
     323250315331243241220233431245315010053001,
     543332113331202143330221552351220120102032,
     321135314032553254225331143250330130102010,
     452255214121122332332423401301135010051022,
     523210114222303145322532543234330330301000,
     503330311531553142222512533232121010013031,
     403155314112451132222432123201310530503021,
     253214114521033220333522423254313030032000] (by decide +kernel)

private theorem batch10_3_2_5 : Covered 10 3 2 5 := by
  unfold Covered
  exact checked
    [433353323132522220320232512110315010053032,
     453350334432303223323422023121211020011042,
     253350331532402203321321323121315030052031,
     252330233222122341215423032310314010043042,
     433305335532233230320231252151210110102032,
     303303333133543252225421013115310410403011,
     42325214223552154223133502102310130103022,
     352350230323242343330221243141211020011042,
     543304324232352250320531522121311030011021,
     53352333422053254321421423120310120101021,
     403352335532303223313521512102311020011032,
     533212320532132130310221253151314030043032,
     403313322532252150310521532132310130102032,
     353345330222253252324431401101210110102022,
     432225230423402320311531532132211010013042,
     513325313221303203314021542152321030013031,
     211130333231543223314022453250320530502000,
     502200215121122332332523541341130410401022,
     43334314331053153112522513205121030012011,
     543314325532542242322031301102210130102020] (by decide +kernel)

private theorem batch10_3_3_3 : Covered 10 3 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [403352325132353223313521522151201030053032,
       413345335232322225320131153154304030500121,
       323340321522553242312531543141201020043022,
       543334331333202214314331313155305020052011,
       13351321432233245322421432130300230320142,
       423353325122503253213231253110200530512032,
       543334334333343321220121152150200510553011,
       522332332523543344230521512114204020011022,
       233354321532513214220421433135305020300112,
       533345330332413235315431432110300220212011,
       433354324532533231322531502112302010012041,
       23232222432413255315431453115305030012021,
       53345332532132214214231212145205030043021,
       213305325232253235215431432141301030042021,
       13351321432233245322421432130300230320141,
       433325325332303212312521553115105020013032,
       423335334432452225315121023115205030011022,
       313354324532423252212131103145205010043022,
       413321331333443240223331351105205510502012,
       123135334532513330325432213140200330342010,
       303214322532242143313521523110200530513042,
       523355334532432245215131043112302030011021,
       413352333022153152312531513140200420443021,
       543342332433423355315012151213203020011021,
       453354332032153252322321322104304130102020,
       402224234523133352212131153155105020052022,
       451141220323553132333523442110205120053012,
       312253233523243310215431412145305010042012,
       252254224223252354214131053113303030011022,
       523345334032312225315431432123103020023001,
       453305323532523115215331352112102030012032,
       233242224432533340333232511150305510053000] (by decide +kernel)
  exact checked
    [242155313033521151324532422110300430412022,
     253352332133313215323421402105205330301030,
     213343322032343245315131143123203020023040,
     433354324532533231322531502112302010012040,
     353315322332323225225431403115200130050130,
     323315220532523124314121142105205410403022,
     202215333431422124214131133150200520553022,
     252353230133342145215421422120300330321002,
     511140322432353255315332432220205230053000,
     533334311531033114122522513240300510542011,
     533355320332343242321411442105205220203000,
     523321313231351254324532501213303020011031,
     533340321332343155315411432112202020013011,
     303214322532242143313521523110200530513040,
     543350221432553253313211353104201020413010,
     533355335332323242222532101144204010041000,
     202215113413422324234113131350200520551022,
     342140212121422335135113142303203230201042] (by decide +kernel)

private theorem batch10_3_3_4 : Covered 10 3 3 4 := by
  unfold Covered
  exact checked
    [23305335332432235321231253150300130510131,
     152131225433043351215531203302302430403021,
     123352322432303245320131133134204020031042,
     53250323131452223315532533302301030211031,
     303354322532523224220531512114204030011022,
     503345332032413212312321312105305430402021,
     13223321531212143225231303255305030053031,
     323315325332353202312131102145205030042031,
     123352322432303245320131133134204020031041,
     453335332032553203313231212150200110152032,
     503312323032233135215531522141301020043032,
     513345320533313113310232543220304220042020,
     433353323032523212212531502110100530512032,
     343342325222203205315521513140200110143022,
     53350333132253253323421432110300230212030,
     453301325032243243321531512120200320323040,
     312250330223532135215431453102302120102032,
     533345334132022235315431402130100120133011,
     343304324132052153313531522110300210212042,
     353353333233023225320421412115205030011030,
     503345332032413212312321312105305430402020,
     343302315431413123323032521250200110153041,
     453330311532431152224431033101305030152011,
     352350231233042145215421432131301030031012,
     543340312531143120123522523201301510502021,
     533331310331051254324532521210300220211031,
     533354322122142130310531512134104030033011,
     503345314311543110325532522212202020013020,
     313350220232533135315421452102202130103030,
     42131212321422321131523502334104030031042] (by decide +kernel)

private theorem batch10_3_3_5 : Covered 10 3 3 5 := by
  unfold Covered
  exact checked
    [433301322522553202212121103103303530503032,
     53345332433312225315431423100300120102021,
     532343333523503300232521512110200220211032,
     343305322032023225221521543140300120410122,
     153305333532242205215131103120200330322031,
     323310320332303252312131152140200530542031,
     423305325032533203213231213150200110153032,
     523332332433553251224431401110200010012022,
     23353334122253153313531523101201020003031,
     303203322532532225215131023114304030011032,
     422204234023353321210531522150300110152022,
     42254232023352330311431432102202130101042,
     553105320321423351325311302120300120123032,
     303303333233423220324521512110200430411040,
     433325221532533130310221202115205010013032,
     312220334531532135215231243101201020003032,
     151100322432552153324532043332300320202000,
     23313321421403103213231213145205020043041,
     543355335432433203223532211100200110101010,
     312220114513532335235213241301201020001032] (by decide +kernel)

private theorem batch10_4_2_3 : Covered 10 4 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [344414432443243244424242014114314040041023,
       434441212431414220431241344344423030034033,
       244444444444434310323441413113210330302013,
       204312414344243141214442344341420340303023,
       34444434143344244323421413113410240204013,
       444213414142412134314244244330432030024023,
       244441444342324220414221314313430440401022,
       314134443043122114424343423223412030024033,
       244444434343344344432142202112410120101023,
       422112422444404441423443431323411040014022,
       123232214144244143414043144331422030024023,
       344414412443424244412032413141430430402023,
       434434442443444242422432413104311030011023,
       424444444043214232423121144143310340303032,
       324433443043214242424121134134310440403032,
       322140432431234343314242344214444030044003,
       434204411333424142444444332334420210204002,
       124123434344413124214442243201433040033023,
       134433442142134232422441201342434030041032,
       334432442344124224421421414310134030041032,
       224421441244414313434332344140213010032032,
       434433442443434332432142202112411010012032,
       443334440434144242321221243141410440403023,
       412134434442434424314142124120433030034032,
       233432341244414214424432433104313030031033,
       444234434142434420432431412112413030034022,
       144134324241244421410332214444430420403022,
       304342441341343141212443414244422030024022,
       124420433443324224323421414113413030034032,
       314142323444434312213043234114422030024032,
       244444434343344344432142202112410120101022,
       414314434243214313434332402134410320301013] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [144432332143013212423441434133312030022033,
       424334434143244243423232413110414010044032,
       444414444242214114414033422144323030033022,
       144403432333314214423421444143310430404012,
       323344433431404243311442344433410140102012,
       444413334443434304422421433132410220204002,
       304412432143413344323421432133410240204032,
       124141314344242101432343243244423040033022,
       204414434143313333322321322122410440404032,
       434330434442423224422131144142411030014022,
       244422432333434314424332304113210140101032,
       204441431443343333322321322122410140104032,
       244341411242444134444443203214210430402023,
       444344431431434130424132234431214020044013,
       412124443431434440424132133133434020044013,
       244344434143134242422132044143210310304023,
       134431441444434332430231244242124030041031,
       344344434143124243423132044142210210204023,
       124421441444424323430331344243124030041021,
       222132223443414413430444333241434040044010,
       343343444141142102422442443133430120104013,
       444443431243244334424142012113313020031013,
       424324434343324214424332122120411010014023,
       444441324441243142412343033234421030012033,
       344224212042414343441241413144433020034032,
       444123433442413203324444424124310120103023,
       234431433433034244324321313114414040042013,
       424121412444032321443423144144420430402022,
       104231434441424443131423434124422020024022,
       404321434132134232424221233134410340303033,
       324313433443034234321231242141412040022033,
       424424434443434232422132043141211030011023] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [244314124112323302443343444142430340304001,
       424334434143044241323231212113412040022023,
       423141423432034244334431244123340120104033,
       244344434143134242422132044143210310304032,
       443341423234024243314431243234410120104023,
       244244424142134342432123044143310310304022,
       434234424443444342432141144310312010023021,
       433414344234043242421341322121313030032033,
       403421344142133232324221234134310330304033,
       323413343434033234421241242141312030022033,
       442143441431342241413342024324431040013012,
       444443431243244334424142012113313020031012,
       423434344134043241423241212113312030022023,
       242141324432412112312432444330444040044023,
       242244421443344433430141343314310410404011,
       322243441431344433424031444344430130101011,
       443123441334104243213431443241323020034013,
       412114410342443131424243443342320220204023,
       124241433244444224320132334124430420403020,
       144424434343443243223242203132213010033003,
       33414444342322222324321323124314030044003,
       324433433433244312412431404214120140102031,
       423214422142324143444343444320313010033001,
       433334324432433231421342214110412010024013,
       424134434444444123420323242141231020013032,
       424412432143143343433441433230120410402031,
       234244444441242141234241032334431020013022,
       244342431233313113313341344203424040042031,
       344414434343033134414142123224324030041011,
       434312223043344144413233223243410440403001,
       204241422123134334432431432132410340302032,
       324213423442034334231221243141412040023032] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [424424424442434332432123042141311020011022,
       444210423443424321433131142143210340302012,
       144432332143013112413442434233322030021031,
       434424434342324221324441412110310430401033,
       214442432443314213424321342140310430401033,
       234444434432413234424041312114310340301013,
       214442432443314213424321342140310430401023,
       124320431432444244424142234132410440403020,
       314443433443214212424221242140310430401023,
       344201422331434413323231134344444040042010,
       214442434332314213422441432130310230201033,
       344441314343044232424244143143322040022000,
       323114431332424320423441434123210140102033,
       244412431332344243422141132130310230201033,
       434424434242243214320131142144410410403023,
       244244424142134142412121044343130330304032,
       134332433443204243423232143141414020044030,
       244244424142134142412121044343130330304022,
       124434432343343243322431402142414010042003,
       424442444242214231211441432330134030041022,
       403432324221434114442421343123320330304003,
       434232422442404124414421133333430240201002,
       233431344332343224422421404112311010014033,
       314324424332343242423031144143411010013013,
       34342431442413213313421432131412040023013,
       144204424243343314214441423121410420404022,
       214442432443314213424321342140310430401032,
       324442432143433233423032144141314020043030,
       214442422442314113414313341340230420403022,
       424424444131032342412441142131234020043022,
       134441421442234332434231243140210420401022,
       434204421233324344214341323124410320304002] (by decide +kernel)
  exact checked
    [431332224133341304443321224244410240204002,
     422132422043243134411342434114231030014032,
     342332432442431340411321234312421010014032,
     244412421323344343432141133130210220201032,
     234303314242243241314444444234410110103031,
     444234323143342224414342423102430130104030,
     23141312441444244443432434232431030011021,
     343323320121443113243234242441144020041023,
     434434411222223242334041434343310440401001,
     214303432422424244422432344143311040013020,
     404321434131134132414212233234420340303031,
     324313433443034134311232241241422040021031,
     233231324334343424242441402112311010012033,
     313224344324342442343021143143311010012013,
     424334434143044141313232211213422040021021,
     443344314332024231424343244142210120104030,
     411102324243244244323443444143420320303000,
     344340322311334114324343444244420130102010,
     403114313442334242323342234242431010013030,
     424423431332444240324321324124311020013030,
     424134221043343123414432133231420440403010,
     344442431232334230323221244143311020013030,
     323323323332323224424242144140411010014030,
     144321420432444242324341324124310120103020,
     124431432242242204324131134134314030042020,
     433334324432433231421342214110412010024010] (by decide +kernel)

private theorem batch10_4_2_4 : Covered 10 4 2 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [424223414442314342214044044334310130104033,
       244443443443444313423032414110210430401013,
       44342424221404431432341343144421040013023,
       414102421343244323324044143144410320304023,
       244444434343344344432042212102411020011023,
       404430443343433231324121143144410240204013,
       344441444243034324424332304123212010023003,
       414441433442423223422031044142411040013023,
       314314434242204204324241214114410340303023,
       434402444042244143413241143344234020044002,
       134321230441244240444441324341424040041022,
       404144442333404433231441434234420140101012,
       244434434343144334324042014113313020031013,
       434331434442423224422031044142410130104023,
       34221131343444434424042321331414040044012,
       144444443142144243423041321303430230201012,
       144323434143243243322321304102411040014033,
       144432432043423224324442303113411010014023,
       422140443143444242420443234134310130104032,
       234412432143044341334342043244410320304030,
       414241210443124140442343444224310330304022,
       234413434443433334420421414110310330302013,
       244444434343344344432042212102411020011022,
       314440330243434232324431422124410330304003,
       134324433432404203321331324121412030024033,
       434443443142143243422031044142311040013012,
       314314434242204204324241214114410340303022,
       344444434233234332430442404114211010012032,
       444423334443434314420421433130411020014012,
       344414430143213304324341342144413040032012,
       444441411343434404213442233310310330302012,
       434331434442423224422031044142410130104022] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [434341333442424223324231204104413040034002,
       214440430443343333322321322122411040014032,
       134342433143433232324221204104411040014032,
       144432432043423224324442303113411010014022,
       344344434243204243423232144140211010014033,
       244414434443344241421032043143413020031013,
       344344434243204243423232144140211010014023,
       214430434432414213423442343140310340301013,
       443124423433434412424041334304210140102013,
       324431430443434301311241434234420210204031,
       434334434143134204424132032132410210204013,
       424323433143204214424242413110210440401023,
       134342432143144243320142344140413010032013,
       424331424044234142314443044234211040012032,
       404312320243142141314441443224420340304023,
       324321424044434104424313242344411040012022,
       44310432332334234321231242141413040034033,
       424424434443434232422032143140210130101023,
       314443423342314214424213201304430410404012,
       424434434143424120310441234232321040013021,
       414441423443422323432021044142411040012022,
       432212413332414144420143244110430330303013,
       344344434243204243423232144140211010014032,
       414144314034244443333432142110420330302013,
       444444444342233313230121133130414020044012,
       444134442333414110421421302334420340303012,
       143304343421444143213132133240342040024013,
       343343343144443240422432034132312020021003,
       444444444344334202231233232130212010023002,
       424323433143204214424242413110210440401022,
       134342432143144243320142344140413010032012,
       434221310443324124430432132114320420404033] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [404313424431244142214433403232421020014023,
       213132412443143204320443434213214040042023,
       424431430132144243323432042143410310303013,
       23233424141322231444033144144312030022033,
       333141221321312102344244442430330240203033,
       124441431343324334424032234130210230201031,
       144323434143243243322321304102411040014031,
       244421223033333143413441224201320120103033,
       323341213443044243434142104144424010042012,
       234334434343314342412031013214420420401031,
       323304442043124344224422333144420140103020,
       44210422323334334231221243141413040034032,
       424424424442434332432023142140310120101022,
       324324434243214343423032013114410410402021,
       134324433432404203321331324121412030024031,
       424344334433134221412443304202411020011021,
       24321431243214314430432342233214040042020,
       44230322441322142424143444143310130104033,
       214334434042424224323131144140213010034033,
       144121210442434342312032444141423040033023,
       214334434042424224323131144140213010034023,
       243143324231344440441442304243430140102010,
       314324434042434234322131144140212010024023,
       343344432442414233313041012113410240202013,
       124334424142234204414231212110310430404023,
       344203434241234131213443404214311020013013,
       344244424242204143413221144340131030014032,
       144134213032414121444443432103320430403013,
       244244424142104142412121344340133030034022,
       434444434333233230423231212103410110102033,
       133440341242343241323221043143412040021033,
       304324424332343242423131044143410110103013] (by decide +kernel)
  exact checked
    [434234424142134104414121031332430230204012,
     423332434432434203213231214110410440402003,
     424330434132234234422121034132311030011033,
     302341422441424344414321323104431040012032,
     214334434042424224323131144140213010034032,
     44141423443231342234341202144431040012022,
     214234424041424124213123144340133030034022,
     244443224442332140433211103322414030044002,
     314224424043434334232121144140312010024022,
     334234224442044143413241123302130230204002,
     124234434143234304414221213110210420404022,
     234303424243344240413113142334411010012012,
     141244424132324334440343123120414010043031,
     444342323444024314313412234230410130101031,
     233214214331343102342124141440243030032033,
     43242323421443142212331032431443030034003,
     133240321224343441343241043143212020021033,
     303224344324342442343121043143310110102013,
     123243243234233401311421434130212030022033,
     422232324421433103143224213410340430401003,
     14324424142104312424441431133310330303011,
     434313324211404234424441044344321020013010,
     34433431333123242222132442104414040041030,
     322114430443424221411331043234320420404020,
     204334434242233201421341343141213030032030,
     404441310242322244413133143133322040022030,
     323241112042443133422344024343320430402000,
     131134424243332103424232404324430220203000,
     434332422332342244320231214110410440403000,
     304422322433343101424331212233410120104030] (by decide +kernel)

private theorem batch10_4_2_5 : Covered 10 4 2 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [142140444241143244422131034420430440403023,
       234220214241434430323443044141431040013033,
       34132414032202143433143344424420130104033,
       234443444042014203413241412314430210204032,
       244312424244102120324343044141410330304023,
       44432432443134314324241204104211020014023,
       434444444143324203420221244140311040013032,
       204441423243244343434041012114410440402022,
       424444444142234302430331344140211040012022,
       334432442344424320434032044141210110102032,
       344400430233214321321442424233410440404020,
       334432442344124220421021014314130430401032,
       424240314432244223440334143130341010013033,
       413313313032434201313041244444340440402013,
       344424422021403231430341434332411040013032,
       14442332343404203324431432134412030024003,
       203241411021434312424244244304413040033022,
       304434444342314214324231203104411040013012,
       442134434242014323434033243230441040013030,
       44414433143213334324041042144410340302012,
       433130411342424324430431234430321020014032,
       404341330442434230324331324124410240204002,
       434423310231244330411342424330320140102032,
       344403430442433230422431414112310130104012,
       44131324043344320214444424123421030012033,
       204443433143034232422442403244410130104030,
       103103413121413230433432444223440440404013,
       444440432343344304424242122120310120101023,
       404421434443243241321042202132410340301023,
       204343433243244240321242044141410110102023,
       413302424041434244133042324424420440401002,
       404324434343144243322031032132410140102033] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [234434443343303344420132412110314010042013,
       344303331344421224124441004343430140104011,
       123344212243204404413422404133423040034002,
       3212433441402244422341424121431030013023,
       343343343034443242420432022121410110104033,
       403424344334143243422041032132310130102033,
       303423343434133234422041042142310130102033,
       444440432343344304424242122120310120101022,
       403434344234143242423041022123310130102023,
       204343433243244240321242044141410110102022,
       243241310441102114324242344402344030042023,
       43244324432032434244234124120311010014023,
       343243320134302420444321314114310420403013,
       144432344032424234422031033132210430402003,
       144330430242214214324342403134313010032013,
       313310322424333432442441402102211020013033,
       144242314441404223332431034330431020014031,
       404224424342144343232021033132410140103032,
       304223423442134334232021043142410140103032,
       444221420443434332430231242140211040012022,
       44333211043044342432142322212320430404020,
       134332432343324320431032402244210140102030,
       304444434432423204424141022124311040011023,
       24430433432424224420341342141311030011033,
       24440434332324223420441432131311030011033,
       242112410142404344313443412103432040022023,
       134314320242214234414031042143413040033013,
       424303422443403212413444043221410320304000,
       424413434443204243323242402104311030014030,
       214440320432433234421341303141414010043013,
       434230420442414104414421233333431040011012,
       244312420421443143432031304342210140102023] (by decide +kernel)
  exact checked
    [404421424442242141211041201332430340303022,
     234230424341304102411443421321230140102032,
     11343212342044142431443202331410420404032,
     134433423422203310410431442141414030044012,
     431342331444444134133022332100421040014012,
     44434421433434324214331302102410220204002,
     134214230243214334414021043143413040032012,
     304440422342202143233243211314134010044002,
     433330320332443442441421444140210120101013,
     141434310333214441144321433200324020042013,
     304323433443134134312032041242420140101031,
     123131330444213143223332044240444040042010,
     404334434243144142313032021223420140101021,
     444140111243344200312342424221431030013021,
     343344432422101100412332323244424040044000,
     134144324043423242223041243204431010014020,
     434331430332044220421241242141313030032030,
     403242434032131133413444244204322020023000,
     234334430332024210424141122124313030032030,
     314410432432334232222421403102311030014030] (by decide +kernel)

private theorem batch10_4_3_3 : Covered 10 4 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [324424434243443241424121104144404010044023,
       204443441432434213213441413140400440443013,
       424443443043424223424321313104401030140133,
       324434444043324224423421413103401030130133,
       314423424431424204434321344104304240204003,
       124423434242203213413441414140200330344033,
       344123314241234242324343104434020440304003,
       144443432442403213413241214120200330324033,
       144340434242214224414341324141201030044023,
       344443444243144312322341022110200310314033,
       414413432142103243413241244120200330324033,
       314442434232214214424441403144404010043023,
       414342434232204234414131134134404020034033,
       404334434443214214414341312130300240320233,
       244434434343344313420321343141401020041013,
       424414431332344241422341303120100430424033,
       134434434043434244314221244130300240320203,
       434414431232244241423241203130100430434023,
       404334434443124224414341322130300140310213,
       334432442344124224421421041341401010400332,
       414434433232244243421241203110100430414023,
       444412131341322121233142044404403040434012,
       344443433243023224424441413110300420140133,
       344141334413234242444444024203204301404002,
       324443423342344240411433441302402440040102,
       314324432332343242423131104143403010044033,
       414320434332324214414221213104404340303033,
       334423440242234134414221143340400420440302,
       424323433443034234324331314110404002140113,
       144443422443402313413241214120300320324032,
       144240424241214124434343324341101020044022,
       434310434232214234414121133104404240203023] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [414413422141102143433243244320100320324032,
       444403433242133212212441413140400430444032,
       443343343234124224320141142140400410443023,
       413423342442434232324141103134304010033033,
       313424342342344242323141103143303010043033,
       424414431332344241422341303120100430424032,
       444103424321424332442133244330403401042002,
       444412333442444243420341323130400210233002,
       433412341442424221324341303124304010023023,
       143344340334313223413421424104404120103013,
       414434433232244243421241203110100430414022,
       404424434242234243213131143123303040024002,
       344423433443424220324441412141101020043033,
       244414431432444231420431434140303420300113,
       234443443243214314420132442104204340303030,
       434434432143444140413132134202402430401021,
       134444434043344144311242214234104030034011,
       424424431343444140412332324201401430401021,
       344414442432444240323341323103303210202003,
       124444434332324204324341244130300220320103,
       244303423432424213313441414102202130104033,
       234304424332324214314341314102202130104033,
       323241444243133101412342144340400310344011,
       444403423241132112132443412340400420444032,
       424432432343133234320421444141301020041033,
       344434444342032132411433442324404020200102,
       423332342334134234420421443141401020041023,
       424414421323344341432341302120100420424032,
       434423433243123224320421444141301020041023,
       434414421221244141413243202330300420434022,
       404234424442124124434343321330200140310112,
       344434424341302112432423414302202440040102] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [414434423223244343431241202110100420414022,
       334234221043214324414421424120300340324002,
       344423423442424320234441413141101030042032,
       434404422133142341234441434143103040042012,
       434443433343304312314132141204402030240131,
       424334411412023341421341244333400330303031,
       144442322442414214420331343142402030041022,
       14431421342432323313421423104404430404012,
       24324434243214331311441341240400330430221,
       324412423223432333430141142142302040041032,
       244203433423424313213441414102302120104032,
       234204434323324314214341314102302120104032,
       424432434232143244420341313112202040011022,
       243244323444443444240231212114204030011023,
       423332322332132434240441443141201040041033,
       414323432431433132414132104234404020034031,
       423332322332132434240441443141201040041023,
       444434330441244342413122333240400210243001,
       413321321232322424240441443143203040041023,
       414330434231234114424312313204404240203021,
       434312431431423121414332304224404020024021,
       423312321324302414414221213144304040042023,
       434310434231214134424112133204404240203021,
       333232220224243431311441433112302020014033,
       324444332442124204214431443110200410414023,
       434443444343324312322442042141301020400130,
       234431434432343210414421413134204010034013,
       244344434143134242422132304104404320030120,
       44344324142344142212431434121201040023023,
       424442444243214301321442342140300320430120,
       124442434332044233313411442132302040032003,
       344413323342323212212441013142402030041033] (by decide +kernel)
  exact checked
    [324342323132144243413221204114304010014033,
     424332324132134234414221204113303010014033,
     444443443443404332322121122132202030034000,
     443334442442413244314241202114304010012023,
     243340414421144134424423434210100340314012,
     323213314444244231210243413204304040444020,
     234432432443334231324342043141201030400130,
     144442212441414114410323342342402020043022,
     14431421342432123133423421304404410404012,
     343334320421443143313224124403103240202003,
     324412423221432133410143142342102040043032,
     244203413421424113233443414302102120104032,
     234204414321324114234343314302102120104032,
     424304434143344241322341322102302120104020,
     314303423432444242324131144102202430404030,
     424432432343133134310412444241301010042031,
     434301433242342244324131144132202040033030,
     144334433432424204324341342102202140103020,
     413102431421342214322344334220404230043030,
     414421431243323124314332301204104440040221,
     144332432142133240423431432103403230202030,
     334332330231214134424112134242402030041031,
     144331444141143132223342203220204230043030,
     412120334142212234441441223233400330303030,
     433334324432433231421342204101401240020110] (by decide +kernel)

private theorem batch10_4_3_4 : Covered 10 4 3 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [324440441432404242412441443110200440413023,
       314114314341443202440442144343404002304013,
       204403432342344242421331344140400130410133,
       214414433143434234314021034134404040032013,
       244341430442434230422131144140400240420123,
       304403442342123241311321344102404040420333,
       404403434342324224421331324120400130210133,
       414442431443434230422441402112302010014023,
       324421432332304202423131434110400440140133,
       424343434332314204414121104104404230204033,
       404424432332344242421431404103403130010133,
       234434434143313210424341302144304010044013,
       304423432432434232421331304104404130010133,
       334432442344404101214113142302402440040232,
       404434433232244243421431404102402130010123,
       144444443142144243423041201332100340020312,
       424444413421234304324331304201402030124003,
       224421441244304104213413432301401340030232,
       44144444133441340214242434420023040234002,
       414302434332304224414341323114404020013033,
       143333440344424234410341442320402402400102,
       314302433432404223413441423113403020013033,
       244241420443434330432121144140400240420122,
       144401431043434232323441422132102030033033,
       104403421341324121414323324320400420240332,
       423202214344334332332431404140200140144003,
       424404434043234231323241212131101030033033,
       424343434332314204414121104104404230204032,
       404424432332344242421431404103403130010132,
       404103214342314334412133134344404020044012,
       444420333442444243421341303131401010033012,
       133301341034343242424331322142102040044033] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [123301341034233234423231242134104040034033,
       43312344432424224423241203113400130030123,
       323121311341414210323043344440200440444012,
       423304344034233231423231212131101040034033,
       344424432432444202424131042114304040011023,
       104444434243044144311342314204104230204021,
       304403433143434132411442413220400430240131,
       344424440432444241323341303113303010012013,
       244313423432424203313441404112202030014033,
       234314424332324204314341304112202030014033,
       404404434243344141412342323210400330130111,
       324341121412444104434343204332400340204001,
       144332422432414202312441404131201030034023,
       424243424321314104434113104304404220204032,
       404424422321344142411423404303403120010332,
       414242424221234104434313304304404120104022,
       304423422423434332431321304104404120010132,
       44404421321344123433423424314104040012012,
       404414421221244141413423404302402320030322,
       134424422032023224214331324130300430434003,
       234342410143414214421043344103302301203031,
       204422432433044343413142131210400430140121,
       404414423233242342234441404140100140142022,
       244440320442424224421331343140400130141022,
       434423424323042344430331314112402020100132,
       14320332331334132313442434214404040013031,
       244213433423424303213441404112302020014032,
       234214434323324304214341304112302020014032,
       424432434232043244420221214113403030100122,
       342342432143132301211441404102402440402022,
       144232432423414302212441404131301020034022,
       403344324224324424240431412114204030100123] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [44334334444414132223332043110011440404011,
       214443310422233432344421043243103030042003,
       314302433432404223413441423113403020013031,
       134401431043344142314342321242202030043031,
       124401431043234134313242241234204030033031,
       412210320132233444214341344123403030023013,
       434433433233404124311442014242300201400201,
       414334434343124220421021313104404330301011,
       344420430442443214214241243114104030012023,
       214430430142134234314431432144104030042013,
       244344434143104242422132034134404020300120,
       214431431443303204314321342104104340302013,
       324342323032044243413221214104304110104033,
       124323430142143243313421404140100320344013,
       434334434143134204424132204103203240020110,
       434412313044044241322131143204203040434010,
       214341322032044242412121134104304310304023,
       343340424423442142410442144112100140204022,
       244440210441424124411323342340400120143022,
       344323433043134230324141142124304020024030,
       343334321421443143313024204413103040012013,
       244213413421424103233443404312102020014032,
       123423340132144243413421403140100320343013,
       424314434043344240322341322112302020014020,
       414310433443303244321241214103403420402010,
       244230410421424132132123134310200440414022,
       304223434121433214310132444242402030044030,
       34433431333123242222132404144200440040130,
       34331434332404224423431432112402020013030,
       244330430242233241423431432113403030012030,
       13224313342302232444241244301201430403030,
       214112414032144444423332303304303020432010] (by decide +kernel)
  exact checked
    [433334324432433230420342214110400240120110,
     434130310441443121421332324210400430413011,
     213301432231231133414342304201301440040231] (by decide +kernel)

private theorem batch10_4_3_5 : Covered 10 4 3 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [424440440343344213324241204114204010013033,
       234430434342313220410441424141201030044033,
       244440433442413220410341324131201030034033,
       44440444343244323323041132121201010024033,
       424420433242213240410341344131201030034033,
       24413433443214201211431404120200340324033,
       434304434443033232422141022114404040011033,
       204404434143013213424431344140400320430113,
       434304434443033232422141022114404040011023,
       24430431443434310322142444132400340020230,
       444414442041032123133223024201404040144022,
       334432442344124220421021401301401410040332,
       34414333442441323422421424140400040044002,
       242114334413304400444241234243203040044002,
       244440423443412320410341324131301020034032,
       134441431443304202322431403103403220020133,
       424420423241212140430343344331101020034032,
       434414434143304202322131103103403220020133,
       423430344242213204314121103134404040033033,
       323334430141034443431042142144404020041012,
       433420344342313204314121103124404040023023,
       133341341434303202422441404103303220020133,
       434201413031134141443443304202304020243012,
       433314344134303202422141104103303220020133,
       304440440343324324421232442114204040013030,
       304303444132014323411442343102402410404031,
       204444434332304214323131102143403010044013,
       304314424032034213213231214124304040024033,
       434324432031424412410332304210104140044021,
       204343423032024242212131144113303040014033,
       44404444042244143211433442323103020024002,
       234434434343033300324121444141101020042013] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [434204424442032332432141023114404040011022,
       4404444242312343234131122142102040044022,
       4204222143324334414421434131301040034012,
       324433433033204312412031414204401010140231,
       213304224442434413433143444104104010002012,
       443112444141144140230242204243303030042022,
       304420423023432333431241242140300140141032,
       304214434023034313313221214124204040024032,
       404430434032243244421341323120200140121022,
       204243433023024342312121144113203040014032,
       424330434231214104424112104234304030034031,
       403102342144203444213432342203304010342003,
       414320434131134104424312304224304030024021,
       134441431443304102312432403203403210020231,
       412212322132303444214041044130400230233023,
       424304434043234231422121023114404030011021,
       304402434432043221414421423104204110104023,
       204414324332304210214341313140100440443013,
       344423323342303220210441123140400130141033,
       134330432142143240310421424142102020044023,
       404304434143104224424132324120200340230120,
       324302323132104203413221244110300410414033,
       44441434232304204324131144103403220203030,
       433324244434402420410331122130300120131033,
       304420423021432133411243242340100140143032,
       133430342132144240410421423142102020043023,
       404314434243344242320341302110300220214020,
       204243413021024142132123144313203040014032,
       404321430342042244324131144103203240203030,
       403103443222014144313342443304301040411011,
       244342430442414210411012323303103010333031,
       313342424221244132223332044400400130103030] (by decide +kernel)
  exact checked
    [204324334142344244320341302112402030012020,
     323312433331301100411232244214204040014031] (by decide +kernel)

private theorem batch10_5_2_3 : Covered 10 5 2 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [325423533053235212423141132133512030025024,
       235433541253234233523252103121510230201024,
       325423533053235212423141132133512030025014,
       325430431352335231522151135132310240203024,
       235423533343325323423152025121211050011024,
       325432532243235332422152035131211050011024,
       134231413343232103531251315521520330305014,
       315430432352335232521251235131310140103014,
       235433541253234233523252103121510230201004,
       235423533343325323423152025121211050011004,
       35332413342125533423254332123312050023004,
       205413543232233233522231234132511040015024,
       135232533332235332510341314221540210204014,
       323231212152235413313341025412533050034024,
       232402533151235232553214335212310130105023,
       215232320254312113312354334112530340305014,
       234431533343125222422152313110510350301024,
       325121422221105312422351314331540350303024,
       324421532243135233423152213110510250201024,
       305312512342134322213242215113540150103024,
       325323543054235212323131132133512040025023,
       323221443355224233530251233123523050031003,
       325423533053235212423141132133512030025013,
       234521423232024512433121133133513040035024,
       235323523332325223343154025121411050011023,
       325332542234235432322152035131211050011023,
       235531433353124222522142313110410340301024,
       125232413153215222213145234110433030034024,
       325521432253134233523142213110410240201024,
       235323523332325223313151025421141050014003,
       334332432153025223423341313113513050032014,
       214533533043315213422351332132312030024014] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [333223353252235232351241224320411010014024,
       333531351245014213323331325123413040032014,
       225432442352315202512121334333531050011022,
       24332543252235233213141235313311040013014,
       125433433053324223521341332131311030015014,
       325131453142233101533321134213430230205014,
       234310413232335223322151325331450240201004,
       215403541153213322322342325233511050014020,
       234333443342035123543223315132520110105012,
       125403132255215232421342225433410330301022,
       325413513131033433213252235221530240203013,
       324130423321335412532153235132543020034002,
       212423533254203113243353235232510330301003,
       324432522342334220513241125321530350301002,
       233331543334125222322152314110510350301023,
       325110542351222131341232213231533040035023,
       323321522232135433343154212110510250201023,
       233422411353215130521251323413321020015023,
       333232322142024523353331312113413040035014,
       323220411243235232513253215313543010034021,
       323223253225124120412332333522431010014024,
       333231321242014113313335322523453040031014,
       134303313242325432553141235233530110103011,
       324302322345313132453351234213211030012014,
       124333323042323523451331335131211020014014,
       314313413141331501323235134223250220203014,
       213510452321333132213143323223420240205004,
       324523320343131523211231212521421040013024,
       235521323242133131213352204322543030034020,
       235233522131323233320254314312413050034010,
       235101543221125231423233223233430340305010,
       304331511351234232422352323232530340303000] (by decide +kernel)
  exact checked
    [235432542343135232420132315113310220203020,
     305122322132224231531242234313543010035020,
     133232422341314231543231235202531050013020,
     214330422132235313513121325331542020024020,
     123232522342035332412331214221541050013020,
     215312532354204232511332232113431020014020] (by decide +kernel)

private theorem batch10_5_2_4 : Covered 10 5 2 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [215433512332325203531355335210540230204020,
       235423533343325323423052125120210150101024,
       325432532243235332422052135130210150101024,
       325520541253234301521331335131210320304024,
       215513532342324222520331334130511030015024,
       335123211054235332212252315402533040033004,
       315512533242234233520231224120511030015024,
       325433533143135312422052102131513010035014,
       235423533343325323423052125120210150101004,
       325520542143135302522331315112211040012024,
       205232541351335431313341324201533020033014,
       235132543341305213541243322101530230202024,
       325122411254015323542052232113433020033024,
       325430530243314213523321323123511040015024,
       35432541053335213322151132132410340303014,
       235513532153032131511051233432240250202023,
       234432213343025230522241233123530150105004,
       235432543143235302522132134130510120101024,
       325423542143325303523132124120510120101024,
       315533542153324331320342125120410120101014,
       134131313351014333453252324520420330302014,
       235323523332325223343054125120410150101023,
       325332542234235432322052135130210150101023,
       324530430253315213423321323123411050014024,
       215513543254315310433032235233412020024020,
       232132213154105402533351225223533040033003,
       315512523234233433540221223120511020015023,
       234532453153234302422132135130410120101024,
       124521452353124301421332325120410320301024,
       314433452143325331320352124120510120101014,
       334131212343205532430152135122540320305022,
       234332232055135432420151225213413050031022] (by decide +kernel)
  refine splitCheck 32 ?_ ?_
  · exact checked
      [334101523243234322541351312120550320305012,
       134131213253333120433242014521520350303024,
       24113523352234331423213135501540310305012,
       325332422043333131211341215201453030035014,
       235432543253204302422351313112211030012024,
       324121312352034313351351234502320320304004,
       315530321241115121412332335302422040023024,
       124323413251035433512123235520520140102002,
       323401522054325333313353135131210320304013,
       135301523051325333342354321412322010022023,
       335433540354315221211051322323432010024012,
       325330540234313213523321324123511030015023,
       35332531052335113212154131432340330302013,
       235522531352213223240234315110310340301023,
       335410420352315212513141321323430240205012,
       235332533134235402522142133130510120101023,
       125321532332125201541324323120510340301023,
       315533532154323431420332125120310120101013,
       213513320231132532450343234223213040031024,
       135430531241325432322352334301512030021021,
       205323541341325223321254015122430310303021,
       14321313115204232323241134533253020033024,
       305433311222315522422043324311523030035020,
       135503542243213311530241234232123050031021,
       234332433242203202312345312512151020011024,
       23113252135324523210343133223423040031004,
       114123253025213131443342023512312030022024,
       325523540343335332530231214212121040011001,
       335432443153224332322132105203513020031020,
       125410433243215303422352325123213030032020,
       325423543243025223421032132131312050023020,
       335233523052124132432141234303320350303000] (by decide +kernel)
  exact checked
    [325533542253034323320232132131411040012020,
     213112312042334203522354323232530340305000,
     305432432353334333532042212112212020025000,
     214113533343103212213154324203520330305010,
     235432542343035232421032122121313050033000,
     304303533252233232322342124121511050014000] (by decide +kernel)

private theorem batch10_5_2_5 : Covered 10 5 2 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [235501543143125332322052335103413020031024,
       15431431253235332522351305102210340302024,
       235501543143125332322052335103413020031014,
       15421431353325323523251205103210240202024,
       305533543243205312522342303113210150101024,
       135502543243215331321052335103413020031014,
       325213432221135523523053015310540350304010,
       25432432153135331521351305101210340302014,
       235103523053124102533151234331421050012014,
       103113533053325423543352035231510320301013,
       305103543254132123521232013133542030024024,
       234202433051033133213252235313540150104014,
       13123521321123203543254305133540240203014,
       334430210351315212533341335420531030012014,
       235432543043235312522032034131511020011024,
       325423542043325313523032024121511020011024,
       202101310343315312513154135423523040032014,
       135431543043135321521032034132512020021014,
       235501533132125232212051335403343010034023,
       15331341254235432522351305102210330302023,
       235501533134125432422052335103313020031013,
       15321321352325223513254205403140230201023,
       25523543054325321433132035233410120104020,
       135502533234215431421052335103313020031013,
       324523452053324313423032025121411020011024,
       25332342154135431521351305101210330302013,
       233412310254313203522351305431511050012013,
       25523231351312133413253215200540340304022,
       214331320341333130513245104232533020035014,
       325333412152232331211351025500543040034012,
       105423543352315213420351325120432030021012,
       23233412342324130522331334303530150105004] (by decide +kernel)
  exact checked
    [235430542343025333521332132130411010013014,
     215412543153135320420332232130310240201024,
     25522522342324210510341131331530350304002,
     235432541353315320420132212110310240201024,
     335433542354315201211251302303430210204022,
     332133310144323223523331005432532050025003,
     335433542354315201211251021320433020034012,
     121313413055335421433221035430520240202012,
     333333532054315230213331035112541040012013,
     235332533034235412522042033131511020011023,
     325323532032325213543024023121511040011023,
     305533543121211323411243035430520140102012,
     135331533032135221511021033432542010024013,
     134330431332014233412321231530352050022024,
     314333210341204512423132322530313050033014,
     134330431332014233412321231530352050022014,
     304323422232135533453231203103210240202004,
     324323433232233230213115101503450320304004,
     314303431342333201311221021523250350304014,
     214312433142134220310321231530250230205024,
     334232222232203103413231314503351040015004,
     13232453315312123450243204313210120103014,
     235233432331325103533054314202321040012020,
     125323413054324230422352323103321030015020,
     205431213032134132532353304321420250202020,
     233132411353023220542042234232520150103020,
     205522532333314113410052334333423020032000,
     132233213351123303551132224300542040024020,
     233202543131304203423252133123530240205000,
     123103521053304221513242325423320340303000,
     325331422043124123532032305421213020035000] (by decide +kernel)

private theorem batch10_5_3_3 : Covered 10 5 3 3 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [335433541353334232520331322121501030200114,
       315502542353324312522232215230500340330120,
       323222211354305333553355234201502030124010,
       235523543253204212323131335110200340130124,
       235433433052234231511251233103502303020204,
       235523543253204212323131335110200340130114,
       235313413354035232513142213113303050100214,
       235512543353215232420331312131040303100114,
       315532432343335322422121105101502102020124,
       135533542153125231422031322130100130134014,
       235333533052335212512334321401503020310113,
       325322531352323122512351032410203150300423,
       325323521232313113213351025423503050200413,
       125213552314322423313351205331020150303023,
       335401421341315123531252333132033040200214,
       135520532314322423313351125230300150310213,
       105313343124122123513151325223503030025023,
       215502322131135132512354322403203150103023,
       315232241351233420532121325130301350015013,
       235323523332325223313151105402502110010403,
       335221442332223432312321305530503301035003,
       335303512334135231543231122420013050232013,
       124423533353305223313351322120200250224003,
       335330532124132432212351335130300250320403,
       235333323051233131541254232403502302020103,
       235523533252203412243121335110400330130113,
       35133531334212432543131235230501001132013,
       223132431342105531422343115433020350305010,
       125513323132115233313214205402503201030413,
       205411531232213222423154125430403301035020,
       305423523142212113412313325323503040025022,
       304333421255223523213341323120300340322004] (by decide +kernel)
  exact checked
    [305423523142212113412313325323503040025012,
     334313352135304223513341322132302020034004,
     315512540342232133512313324310402150200222,
     233113353345313532312342304222010240202004,
     234431523342125122412151035331201050300322,
     325112422221235103533154214210503003314022,
     214333543251122320213154235413500301012012,
     315403543252334131211351122320500140210312,
     203131523253135413422353324102300301234021,
     315410533143324123513331234230300250320211,
     235412432053214113312312325230300250234021,
     105313413343215123123143325203503030334011,
     135511542144323203323352333122402030022020,
     315423541353334321411031325220100330230211,
     105433433253134131311232215230400350330111,
     235413530343133121412312325203303150104011,
     235330542331125233413231324321020150204001,
     325420542331323122411352313201501330304001] (by decide +kernel)

private theorem batch10_5_3_4 : Covered 10 5 3 4 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [235523543253214202320121134130300310335024,
       235533540253013231211231234120503240300224,
       235523543253214202320121134130300310335014,
       35413532152024223413331325113303050012024,
       235533523132134223313041025112302050014024,
       35413532152024223413331325113303050012014,
       235533523132134223313041025112302050014014,
       235431541253305202322141322110300350311024,
       135533533043134221520141125103033202200114,
       135523543253034302321151122101202040210124,
       233123143224025221533351035510503130300223,
       335431433232235202512131104103403320305014,
       233121533351035523140252322431303002105013,
       215331341051131423320252325503203350301023,
       334532533132134201411231205103503320304014,
       35432532343105221523331324103400202230104,
       324510532143025223423151124103203210203024,
       123421243221035131322051325303503050335003,
       235323523332325223313051015412502010100403,
       305403542343324322322352325210500150110100,
       325502533352323231440331334132202050031003,
       235533530252012431411221233120503230300423,
       235523533252213402240141133130200310335013,
       35313522151023123343324325413203050011023,
       235533543124133423213031025112202050013023,
       35413532152024223413331325113303050012013,
       235533513121133123243034025412202050013013,
       115112552042034232523243235303403330304000,
       135533523232234213313041015121301050024013,
       135523543253034302321151122101202040210123,
       323322431355204232423351302130100340333004,
       305502541342232133512313324301402050210222] (by decide +kernel)
  exact checked
    [105431531343335333532042222132402020035010,
     333333323041333233420245234101501250201004,
     334332353152134201411251203103303320304014,
     34332422332104521453321323103300205230104,
     234423523342224123211053015302503050320102,
     125423542052334130211343315302503202030102,
     125421542342125201511321031332402050300322,
     335421132051134201413255122302503040320202,
     334330430153334131311351325220500340230211,
     325421542331323122410352303210500330314021,
     135432541343215333510331203203103240020211,
     125430430153235133313132134202403050320121,
     235333433041033133412152125232502030034001,
     215430430253135133313232234201403050310111,
     325423533043035323312112124201403050310111,
     325412432353325123510142103230400330331001,
     35421311342313231433054123120502210025021,
     315403540243323123313351214210500230120201] (by decide +kernel)

private theorem batch10_5_3_5 : Covered 10 5 3 5 := by
  unfold Covered
  refine splitCheck 32 ?_ ?_
  · exact checked
      [35432311342035533513053232121022030014024,
       335413533252033202212351304131501030034014,
       235502533043134233522051323113203010014014,
       305510533242234233522031224112302010015024,
       35533523132134203313241205110300250214024,
       25431531243323201411351302123503050200224,
       35533523132134203313241205110300250214014,
       125530540354025333423232115132202050033000,
       135432530343235202322151104132503002020104,
       235501533132125232212051301433500330030423,
       215331321052035230512334321403503250201023,
       235412323224205501311321305103503250203023,
       215331321052035230512334321403503250201013,
       34521533243135230420251234110200310313024,
       315412540243323203313351302102202350304004,
       15513522321333132511224215403303030005013,
       14502531043315212312351312133203040034014,
       315503443354115321321232004122200201200124,
       335331323153021423143024105233503010035013,
       335313523254032402412351303131501020033013,
       234322313243315213520155005430403320034010,
       232123531044322122320054335130502330025003,
       35533543124133403213231205110200250213023,
       205503533043333231421342225101401340305010,
       35533523232234203313141105120300150124013,
       205510542332323222523041333113403010015003,
       135332520332235102212154103432503001020403,
       334323350235314203513341302130300120134014,
       311303441353334232213252215100402050025022,
       305423511353312330420152325102402201204022,
       125532412321333122250333004303402302204004,
       204422432333132533353125332100400301300104] (by decide +kernel)
  exact checked
    [205403541052132133412343325330200150310112,
     25420542342025232412151311310500320130322,
     325231133221334221511353034400402050025002,
     135431543042135203413251021321501020200312,
     235403531343133130510141325203302040230221,
     23213512052015431413343325333103030034011,
     235403531343133130510141325203302040230211,
     211230330043125231513353234102403040235011,
     35333433241233133410152105230500230234001,
     305412423141133120432132035333010350305011,
     215412540153105323413031324220100330230221,
     202223541131225231333353325400200340304000,
     233213410155324200531151314102303030234011] (by decide +kernel)

private theorem batch10_6_2_3 : Covered 10 6 2 3 := by
  unfold Covered
  exact checked
    [125202632152124122541121214321611060013015,
     222512311064221521311143216212621040016014] (by decide +kernel)

private theorem batch10_6_2_4 : Covered 10 6 2 4 := by
  unfold Covered
  exact checked
    [224111322163216212632054026412520150106010,
     206212630164225312322151125111411020014015,
     216421432242122121211161026520351060013014,
     214302622161113121151265213220641040012014] (by decide +kernel)

private theorem batch10_6_2_5 : Covered 10 6 2 5 := by
  unfold Covered
  exact checked
    [216512632053124222620151122120411030014015,
     223202522062126512431054216311612040026000,
     206412641043203222611231121521250160102014,
     106421642043103211612131211512250260202014] (by decide +kernel)

private theorem batch10_6_3_3 : Covered 10 6 3 3 := by
  unfold Covered
  exact checked
    [126222641121124321520163125420602250200300] (by decide +kernel)

private theorem batch10_6_3_4 : Covered 10 6 3 4 := by
  unfold Covered
  exact checked
    [225412532153024211310121122602041001210615,
     212102311142124621360153125420502102100115] (by decide +kernel)

private theorem batch10_6_3_5 : Covered 10 6 3 5 := by
  unfold Covered
  exact checked
    [212122421221024610531151203601501230204015,
     126520322164206311511252014220402203026000] (by decide +kernel)

private theorem coverage (e i x y : ℕ) (lo : 7 ≤ e) (hi : e ≤ 10)
    (il : 2 ≤ i) (ih : i ≤ e - 4) (xl : 2 ≤ x) (xh : x ≤ 3) (yl : 3 ≤ y) (yh : y ≤ 5) :
    Covered e i x y := by
  interval_cases e <;> interval_cases i <;> interval_cases x <;> interval_cases y
  · exact batch7_2_2_3
  · exact batch7_2_2_4
  · exact batch7_2_2_5
  · exact batch7_2_3_3
  · exact batch7_2_3_4
  · exact batch7_2_3_5
  · exact batch7_3_2_3
  · exact batch7_3_2_4
  · exact batch7_3_2_5
  · exact batch7_3_3_3
  · exact batch7_3_3_4
  · exact batch7_3_3_5
  · exact batch8_2_2_3
  · exact batch8_2_2_4
  · exact batch8_2_2_5
  · exact batch8_2_3_3
  · exact batch8_2_3_4
  · exact batch8_2_3_5
  · exact batch8_3_2_3
  · exact batch8_3_2_4
  · exact batch8_3_2_5
  · exact batch8_3_3_3
  · exact batch8_3_3_4
  · exact batch8_3_3_5
  · exact batch8_4_2_3
  · exact batch8_4_2_4
  · exact batch8_4_2_5
  · exact batch8_4_3_3
  · exact batch8_4_3_4
  · exact batch8_4_3_5
  · exact batch9_2_2_3
  · exact batch9_2_2_4
  · exact batch9_2_2_5
  · exact batch9_2_3_3
  · exact batch9_2_3_4
  · exact batch9_2_3_5
  · exact batch9_3_2_3
  · exact batch9_3_2_4
  · exact batch9_3_2_5
  · exact batch9_3_3_3
  · exact batch9_3_3_4
  · exact batch9_3_3_5
  · exact batch9_4_2_3
  · exact batch9_4_2_4
  · exact batch9_4_2_5
  · exact batch9_4_3_3
  · exact batch9_4_3_4
  · exact batch9_4_3_5
  · exact batch9_5_2_3
  · exact batch9_5_2_4
  · exact batch9_5_2_5
  · exact batch9_5_3_3
  · exact batch9_5_3_4
  · exact batch9_5_3_5
  · exact batch10_2_2_3
  · exact batch10_2_2_4
  · exact batch10_2_2_5
  · exact batch10_2_3_3
  · exact batch10_2_3_4
  · exact batch10_2_3_5
  · exact batch10_3_2_3
  · exact batch10_3_2_4
  · exact batch10_3_2_5
  · exact batch10_3_3_3
  · exact batch10_3_3_4
  · exact batch10_3_3_5
  · exact batch10_4_2_3
  · exact batch10_4_2_4
  · exact batch10_4_2_5
  · exact batch10_4_3_3
  · exact batch10_4_3_4
  · exact batch10_4_3_5
  · exact batch10_5_2_3
  · exact batch10_5_2_4
  · exact batch10_5_2_5
  · exact batch10_5_3_3
  · exact batch10_5_3_4
  · exact batch10_5_3_5
  · exact batch10_6_2_3
  · exact batch10_6_2_4
  · exact batch10_6_2_5
  · exact batch10_6_3_3
  · exact batch10_6_3_4
  · exact batch10_6_3_5


private theorem solve {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e+1)) (st : t y + ∑ j ∈ T, t j = 2 * (e+1))
    (hS : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (hT : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (all : Covered e S.card (d x) (t y)) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  obtain ⟨AL, ha, la⟩ := enumerateLabels d S 3 hS
  obtain ⟨BL, hb, lb⟩ := enumerateLabels t T 3 hT
  have hp : (AL, BL) ∈ pairs e S.card (d x) (t y) := by
    rw [pairs, show 2*(e+1) - d x = ∑ i ∈ S, d i by omega,
      show 2*(e+1) - t y = ∑ j ∈ T, t j by omega,
      show e - 2 - S.card = T.card by omega]
    exact List.mem_flatMap.mpr ⟨AL, ha, List.mem_map.mpr ⟨BL, hb, rfl⟩⟩
  obtain ⟨c, hc⟩ := all _ hp
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
  let w := c % 10
  let z := c / 10 % 10
  let L := edges e (c / 100)
  obtain ⟨u, v, hu, hv, hfr⟩ := frame_of_lists (d x) (t y) AL BL w z L
    hc.1.1 hc.1.2 hc.2 hx hy la lb
  have hL : ∀ k a, (edges k a).length = k := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; simp [edges, ih]
  have len : L.length = e := hL _ _
  have hd_eq : (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else if i = x then d x else 0) =
      remDeg d S x u := by
    funext i
    by_cases hi : i ∈ S
    · simp [remDeg, hi]
    · by_cases hix : i = x
      · subst i; have hxu : x ≠ u := fun h => hx (h ▸ hu); simp [remDeg, hi, hxu]
      · simp [remDeg, hi, hix]
  have ht_eq : (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else if j = y then t y else 0) =
      remDeg t T y v := by
    funext j
    by_cases hj : j ∈ T
    · simp [remDeg, hj]
    · by_cases hjy : j = y
      · subst j; have hyv : y ≠ v := fun h => hy (h ▸ hv); simp [remDeg, hj, hyv]
      · simp [remDeg, hj, hjy]
  rw [len, hd_eq, ht_eq] at hfr
  exact ⟨u, v, hu, hv, hfr⟩

end SmallFrames

open SmallFrames

theorem OMA.solution : OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m e d t x y S T hx hy he hs ht hlo hhi sd st dx dx' ty ty' hS hT _
  exact solve hx hy he sd st hS hT (coverage e S.card (d x) (t y) hlo hhi hs
    (by omega) dx dx' ty ty')
