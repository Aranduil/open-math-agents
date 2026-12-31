import OMAStatements.S_oeis_a285678
import Mathlib

/-!
The third iterate splits the word into blocks 01001 and 010.  A conjugate
split aligns the replacement scan. Count the selected letters at the
start of each output block to identify the successive Nat.nth positions.
-/

namespace OMA.P285678

open OMA.S_oeis_a285678

lemma sig_append (u v : List ℕ) : sig (u ++ v) = sig u ++ sig v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [sig, ih]

lemma sig_prefix {u v : List ℕ} (h : u <+: v) : sig u <+: sig v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨sig t, (sig_append u t).symm⟩

lemma fib_prefix (n : ℕ) : fib n <+: fib (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact sig_prefix ih

lemma fib_prefix_le {i K : ℕ} (h : i ≤ K) : fib i <+: fib K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (fib_prefix K)

lemma sig_cons_head (x : ℕ) (t : List ℕ) : ∃ r, sig (x :: t) = 0 :: r := by
  cases x <;> exact ⟨_, rfl⟩

lemma fib_head (n : ℕ) : ∃ t, fib n = 0 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show ∃ r, sig (fib n) = 0 :: r
    rw [ht]; exact sig_cons_head 0 t

lemma length_sig_ge (u : List ℕ) : u.length ≤ (sig u).length := by
  induction u with
  | nil => simp [sig]
  | cons x t ih => cases x <;> simp [sig] <;> omega

lemma length_fib (n : ℕ) : n + 1 ≤ (fib n).length := by
  induction n with
  | zero => simp [fib]
  | succ n ih =>
    show n + 2 ≤ (sig (fib n)).length
    obtain ⟨t, ht⟩ := fib_head n
    rw [ht] at ih ⊢
    have := length_sig_ge t
    simp [sig] at ih ⊢
    omega

lemma fw_eq' {i K : ℕ} (h : i < (fib K).length) : fw i = (fib K).getD i 0 := by
  unfold fw
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rcases le_total K (i + 1) with hK | hK
  · obtain ⟨t, ht⟩ := fib_prefix_le hK
    rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
  · obtain ⟨t, ht⟩ := fib_prefix_le hK
    rw [← ht, List.getD_eq_getElem?_getD (l := fib (i + 1) ++ t), List.getElem?_append_left hlen,
      ← List.getD_eq_getElem?_getD]

def localRule (x y z : ℕ) := (x=0 ∨ x=1) ∧ (x=1 → y=0) ∧ (x=0 → y=0 → z=1)

lemma triple (u : List ℕ) (j : ℕ) (h : j+2 < (sig (sig (sig u))).length) :
    let l := sig (sig (sig u))
    localRule (l.getD j 0) (l.getD (j+1) 0) (l.getD (j+2) 0) := by
  induction u generalizing j with
  | nil => simp [sig] at h
  | cons x u ih =>
    have a : (sig (sig (sig u))).getD 0 0=0 ∧
        (0 < (sig (sig (sig u))).length → (sig (sig (sig u))).getD 1 0=1) := by
      rcases u with _|⟨(_|_),_⟩ <;> simp [sig,List.getD_cons_succ]
    cases x with
    | zero =>
      rcases j with _|_|_|_|_|j
      all_goals try exact ih j (by simp [sig] at h; omega)
      all_goals simp [sig,localRule,List.getD_cons_succ,a.1] at h ⊢ <;> grind
    | succ =>
      rcases j with _|_|_|j
      all_goals try exact ih j (by simp [sig] at h; omega)
      all_goals simp [sig,localRule,List.getD_cons_succ,a.1] at h ⊢ <;> grind

lemma rule (p : ℕ) : localRule (fw p) (fw (p+1)) (fw (p+2)) := by
  have h := length_fib (p+3)
  rw [fw_eq' (K:=p+3) (by omega),fw_eq' (K:=p+3) (by omega),fw_eq' (K:=p+3) (by omega)]
  exact triple (fib p) p (by change p+2 < (fib (p+3)).length; omega)

lemma fw_letter (p : ℕ) : fw p=0 ∨ fw p=1 := (rule p).1
lemma F1 (p : ℕ) : fw p=1 → fw (p+1)=0 := (rule p).2.1
lemma F0 (p : ℕ) : fw p=0 → fw (p+1)=0 → fw (p+2)=1 := (rule p).2.2

/-! ### A conjugate of the cube of the morphism -/

/-- `rho`: 0 -> 10010, 1 -> 010, a conjugate of the cube of the Fibonacci morphism. -/
def rho : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 1 :: 0 :: 0 :: 1 :: 0 :: rho t
  | _ :: t => 0 :: 1 :: 0 :: rho t

lemma rho_append (u v : List ℕ) : rho (u ++ v) = rho u ++ rho v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [rho, ih]

lemma conj (u : List ℕ) : [0, 1, 0, 0, 1, 0] ++ rho u = sig (sig (sig u)) ++ [0, 1, 0, 0, 1, 0] := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    rw [show x :: t = [x] ++ t from rfl, rho_append, sig_append, sig_append, sig_append,
      List.append_assoc (sig (sig (sig [x])))]
    rw [← ih, ← List.append_assoc, ← List.append_assoc]
    congr 1
    cases x <;> rfl

lemma length_rho_cons (x : ℕ) (t : List ℕ) :
    (rho (x :: t)).length = (if x = 0 then 5 else 3) + (rho t).length := by
  cases x <;> simp [rho] <;> omega

/-- Start of the block of letter `j` of the Fibonacci word inside `010010 rho(fw)`. -/
def P : ℕ → ℕ
  | 0 => 6
  | j + 1 => P j + (if fw j = 0 then 5 else 3)

/-- Start of the output block of letter `j` inside `012 nu(fw)`. -/
def Kk : ℕ → ℕ
  | 0 => 3
  | j + 1 => Kk j + (if fw j = 0 then 2 else 3)

lemma take_fib (j : ℕ) : (fib (j + 2)).take j = (List.range j).map fw := by
  apply List.ext_getElem
  · have := length_fib (j + 2)
    simp only [List.length_take, List.length_map, List.length_range]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hl : i < (fib (j + 2)).length := by rw [List.length_take] at h1; omega
    rw [fw_eq' hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

lemma P_eq (j : ℕ) : P j = 6 + (rho ((List.range j).map fw)).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [P, ih, List.range_succ, List.map_append, rho_append, List.length_append]
    simp only [List.map_cons, List.map_nil]
    rw [length_rho_cons]; simp [rho]; omega

/-- The block lemma: `fw` at `P j + r` is letter `r` of `rho [fw j]`. -/
lemma block (j r : ℕ) (hr : r < (rho [fw j]).length) :
    fw (P j + r) = (rho [fw j]).getD r 0 := by
  set U := fib (j + 2) with hU
  have hlenU : j + 3 ≤ U.length := length_fib (j + 2)
  have hj : j < U.length := by omega
  have hfj : U[j] = fw j := by
    rw [fw_eq' hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hsplit : U = (U.take j ++ [fw j]) ++ U.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hfj, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  have hconj := conj U
  have hlen3 : (sig (sig (sig U))).length = (rho U).length := by
    have := congrArg List.length hconj
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hPj : P j = 6 + (rho (U.take j)).length := by rw [P_eq, ← take_fib j]
  have hdrop : 6 ≤ (rho (U.drop (j + 1))).length := by
    have hd : 2 ≤ (U.drop (j + 1)).length := by simp; omega
    obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil (show U.drop (j + 1) ≠ [] by
      intro h; rw [h] at hd; simp at hd)
    have ht : t ≠ [] := by intro h; rw [hyt, h] at hd; simp at hd
    obtain ⟨y', t', hyt'⟩ := List.exists_cons_of_ne_nil ht
    rw [hyt, hyt', length_rho_cons, length_rho_cons]; split_ifs <;> omega
  have hrhoU : (rho U).length = (rho (U.take j)).length + (rho [fw j]).length +
      (rho (U.drop (j + 1))).length := by
    conv_lhs => rw [hsplit]
    rw [rho_append, rho_append]; simp only [List.length_append]
  have hidx : P j + r < (rho U).length := by omega
  have hfib : fib (j + 2 + 3) = sig (sig (sig U)) := rfl
  rw [fw_eq' (K := j + 2 + 3) (by rw [hfib, hlen3]; exact hidx)]
  have hget : (fib (j + 2 + 3)).getD (P j + r) 0 =
      ([0, 1, 0, 0, 1, 0] ++ rho U).getD (P j + r) 0 := by
    rw [hconj, hfib, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hlen3]; exact hidx)]
  rw [hget]
  have e : [0, 1, 0, 0, 1, 0] ++ rho U =
      (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]) ++ rho (U.drop (j + 1)) := by
    conv_lhs => rw [hsplit]
    rw [rho_append, rho_append]; simp only [List.append_assoc]
  have hl1 : ([0, 1, 0, 0, 1, 0] ++ rho (U.take j)).length = P j := by
    rw [List.length_append, hPj]; simp
  have hl2 : (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]).length =
      P j + (rho [fw j]).length := by
    rw [List.length_append, hl1]
  have hlt : P j + r < (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]).length := by
    rw [hl2]; omega
  have hle : ([0, 1, 0, 0, 1, 0] ++ rho (U.take j)).length ≤ P j + r := by rw [hl1]; omega
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_append_right hle, hl1, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

lemma blk0 (j : ℕ) (h : fw j = 0) :
    fw (P j) = 1 ∧ fw (P j + 1) = 0 ∧ fw (P j + 2) = 0 ∧ fw (P j + 3) = 1 ∧ fw (P j + 4) = 0 := by
  have b0 := block j 0 (by simp [h, rho]); have b1 := block j 1 (by simp [h, rho])
  have b2 := block j 2 (by simp [h, rho]); have b3 := block j 3 (by simp [h, rho])
  have b4 := block j 4 (by simp [h, rho])
  simp only [h, rho, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at b0 b1 b2 b3 b4
  exact ⟨b0, b1, b2, b3, b4⟩

lemma blk1 (j : ℕ) (h : fw j = 1) :
    fw (P j) = 0 ∧ fw (P j + 1) = 1 ∧ fw (P j + 2) = 0 ∧ fw (P j + 3) = 1 ∧ P (j + 1) = P j + 3 := by
  have b0 := block j 0 (by simp [h, rho]); have b1 := block j 1 (by simp [h, rho])
  have b2 := block j 2 (by simp [h, rho])
  simp only [h, rho, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at b0 b1 b2
  have hP : P (j + 1) = P j + 3 := by simp [P, h]
  obtain ⟨n0, -, -, -, -⟩ := blk0 (j + 1) (F1 j h)
  rw [hP] at n0
  exact ⟨b0, b1, b2, n0, hP⟩

lemma scan (j : ℕ) (e : pos (Kk j) = P j) :
    pos (Kk (j+1)) = P (j+1) ∧
    (if fw j=0 then w (Kk j)=1 ∧ w (Kk j+1)=2
     else w (Kk j)=0 ∧ w (Kk j+1)=1 ∧ w (Kk j+2)=0) := by
  rcases fw_letter j with h|h
  · obtain ⟨b0,b1,b2,b3,b4⟩ := blk0 j h
    have p : pos (Kk j+1) = P j+1 := by rw [pos,e]; simp [b0]
    rw [P,Kk,if_pos h,if_pos h,if_pos h,show Kk j+2=Kk j+1+1 by omega,pos,p]
    simp [w,e,p,Nat.add_assoc,b0,b1,b2,b3,b4]
  · obtain ⟨b0,b1,b2,b3,-⟩ := blk1 j h
    have p : pos (Kk j+1) = P j+1 := by rw [pos,e]; simp [b0,b1]
    have q : pos (Kk j+2) = P j+2 := by
      rw [show Kk j+2=Kk j+1+1 by omega,pos,p]
      simp [Nat.add_assoc,b1,b3]
    have nh : fw j ≠ 0 := by omega
    rw [P,Kk,if_neg nh,if_neg nh,if_neg nh,show Kk j+3=Kk j+2+1 by omega,pos,q]
    simp [w,e,p,q,Nat.add_assoc,b0,b1,b2,b3]

lemma sim (j : ℕ) : pos (Kk j) = P j := by
  induction j with
  | zero => show pos 3 = 6; decide
  | succ j ih => exact (scan j ih).1

abbrev C (j : ℕ) := Nat.count (fun k => w k=0) (Kk j)

lemma step (j : ℕ) : C (j+1) = C j + if fw j=0 then 0 else 2 := by
  have h := (scan j (sim j)).2
  unfold C
  rw [Kk]
  by_cases e : fw j=0
  · rw [if_pos e] at h
    rw [if_pos e,if_pos e,show Kk j+2=Kk j+1+1 by omega,Nat.count_succ,Nat.count_succ]
    simp [h.1,h.2]
  · rw [if_neg e] at h
    rw [if_neg e,if_neg e,show Kk j+3=Kk j+1+1+1 by omega,Nat.count_succ,Nat.count_succ,Nat.count_succ]
    simp [h.1,h.2.1,h.2.2,Nat.add_assoc]

-- Move between two successive 010 blocks. There are one or two short blocks between them.
lemma advance (j : ℕ) (h : fw j=1) :
    ∃ i, fw i=1 ∧ C i=C j+2 ∧ (Kk i=Kk j+5 ∨ Kk i=Kk j+7) := by
  have h1 := F1 j h
  rcases fw_letter (j+2) with h2|h2
  · refine ⟨j+1+1+1,F0 _ h1 h2,?_⟩
    simp [step,Kk,h,h1,h2,Nat.add_assoc]
  · refine ⟨j+1+1,h2,?_⟩
    simp [step,Kk,h,h1,Nat.add_assoc]

lemma indices (m : ℕ) : ∃ j, fw j=1 ∧ C j=2*m+1 := by
  induction m with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨j,h,g⟩ := ih
    obtain ⟨i,f,d,-⟩ := advance j h
    exact ⟨i,f,by omega⟩

lemma letter (j : ℕ) (e : fw j=1) :
    a (C j+1)=Kk j+1 ∧ a (C j+2)=Kk j+3 := by
  have h := (scan j (sim j)).2
  rw [if_neg (by omega)] at h
  have q := Nat.nth_count (p:=fun k => w k=0) h.2.2
  rw [show Kk j+2=Kk j+1+1 by omega,Nat.count_succ,Nat.count_succ] at q
  simp [h.1,h.2.1] at q
  have r := Nat.nth_count (p:=fun k => w k=0) h.1
  unfold a C
  rw [Nat.add_sub_cancel,show ∀ x : ℕ, x+2-1=x+1 by intro; omega,r,q]
  exact ⟨rfl,rfl⟩


lemma starts : a 1 = 1 ∧ a 2 = 6 := by
  have p := Nat.nth_count (p:=fun k => w k=0) (n:=0) (by decide)
  rw [show Nat.count (fun k => w k=0) 0 = 0 by decide] at p
  have q := letter 1 (by decide)
  rw [show C 1=1 by decide,show Kk 1=5 by decide] at q
  exact ⟨by unfold a; rw [show 1-1=0 by decide,p],q.1⟩

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 1 / t = 2 * (4 - Real.sqrt 5) / 11 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold t
    linear_combination (-1 / 11 : ℝ) * hs
  have hu : 1 / u = (7 + Real.sqrt 5) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold u
    linear_combination (-1 / 44 : ℝ) * hs
  have hv : 1 / v = (3 * Real.sqrt 5 - 1) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold v
    linear_combination (9 / 44 : ℝ) * hs
  rw [ht, hu, hv]; ring


end OMA.P285678

open OMA.S_oeis_a285678 OMA.P285678 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285678.main := by
  refine ⟨slopes, fun n hn => ?_⟩
  by_cases e : n=2
  · subst n; rw [show 2-1=1 by decide,starts.1,starts.2]
    decide
  obtain ⟨j,h,g⟩ := indices ((n-3)/2)
  obtain ⟨i,f,d,l⟩ := advance j h
  by_cases b : n=C j+2
  · rw [show n-1=C j+1 by omega,b,(letter j h).1,(letter j h).2]; omega
  rw [show n-1=C j+2 by omega,show n=C i+1 by omega,(letter j h).2,(letter i f).1]
  omega
