import OMAStatements.S_mo_229999_c2
import Mathlib

namespace MaxK
open Finset OMA.S_mo_229999_c2

/-! ### the abstract problem on indices -/

/-- elements covered by the index set `M` -/
def U (a b : ℕ → ℕ) (M : Finset ℕ) : Finset ℕ := M.biUnion fun j => Icc (a j) (b j)

lemma mem_U {a b : ℕ → ℕ} {M : Finset ℕ} {x : ℕ} :
    x ∈ U a b M ↔ ∃ j ∈ M, a j ≤ x ∧ x ≤ b j := by simp [U]

/-- `r p` is the largest right end of an interval through `p`, attained by `J p` -/
def Reach (n m : ℕ) (a b r J : ℕ → ℕ) : Prop := ∀ p, 1 ≤ p → p ≤ n →
  (r p = 0 ∧ ∀ j < m, a j ≤ p → ¬ p ≤ b j) ∨
  (J p < m ∧ a (J p) ≤ p ∧ p ≤ r p ∧ b (J p) = r p ∧ ∀ j < m, a j ≤ p → p ≤ b j → b j ≤ r p)

def Rec (r S : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (c p : ℕ) : Prop :=
  G (c + 1) p = if 0 < r p then max (G (c + 1) (p + 1)) (S p - S (r p + 1) + G c (r p + 1))
    else G (c + 1) (p + 1)

structure Table (n m k : ℕ) (a b w r J S : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Prop where
  hb : ∀ j < m, b j ≤ n
  reach : Reach n m a b r J
  hS : ∀ p, 1 ≤ p → p ≤ n + 1 → S p = ∑ x ∈ Icc p n, w x
  g0 : ∀ p, G 0 p = 0
  gn : ∀ c, G c (n + 1) = 0
  grec : ∀ c < k, ∀ p, 1 ≤ p → p ≤ n → Rec r S G c p

variable {n m k : ℕ} {a b w r J S : ℕ → ℕ} {G : ℕ → ℕ → ℕ}

lemma Table.r_le (T : Table n m k a b w r J S G) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n) : r p ≤ n := by
  rcases T.reach p h1 h2 with h | h
  · omega
  · rw [← (h.2.2).2.1]; exact T.hb _ h.1

lemma Table.seg (T : Table n m k a b w r J S G) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n) (h3 : p ≤ r p) :
    S p - S (r p + 1) = ∑ x ∈ Icc p (r p), w x := by
  have h4 := T.r_le h1 h2
  rw [T.hS p h1 (by omega), T.hS (r p + 1) (by omega) (by omega)]
  have : Icc p n = Icc p (r p) ∪ Icc (r p + 1) n := by ext x; simp; omega
  rw [this, sum_union]
  · omega
  · rw [disjoint_left]; intro x; simp; omega

lemma Table.upper (T : Table n m k a b w r J S G) (c : ℕ) (hc : c ≤ k) :
    ∀ d p, p + d = n + 1 → 1 ≤ p → ∀ M ⊆ range m, M.card ≤ c →
      ∑ x ∈ U a b M ∩ Icc p n, w x ≤ G c p := by
  induction c with
  | zero =>
    intro d p _ _ M _ hM
    have : M = ∅ := card_eq_zero.1 (by omega)
    simp [this, U]
  | succ c ihc =>
    intro d
    induction d with
    | zero =>
      intro p hp _ M _ _
      have : Icc p n = ∅ := Icc_eq_empty (by omega)
      simp [this]
    | succ d ihd =>
      intro p hp hp1 M hM hMc
      have hrec := T.grec c (by omega) p hp1 (by omega)
      unfold Rec at hrec
      by_cases hU : p ∈ U a b M
      · obtain ⟨j0, hj0, h1, h2⟩ := mem_U.1 hU
        have hj0m := mem_range.1 (hM hj0)
        rcases T.reach p hp1 (by omega) with h | h
        · exact absurd h2 (h.2 j0 hj0m h1)
        · obtain ⟨-, -, h3, -, h5⟩ := h
          have h6 := h5 j0 hj0m h1 h2
          have hrn := T.r_le hp1 (by omega : p ≤ n)
          rw [if_pos (by omega)] at hrec
          have hsub : U a b M ∩ Icc p n ⊆
              Icc p (r p) ∪ (U a b (M.erase j0) ∩ Icc (r p + 1) n) := by
            intro x hx
            rw [mem_inter, mem_Icc, mem_U] at hx
            obtain ⟨⟨j, hj, hx1, hx2⟩, hx3, hx4⟩ := hx
            rw [mem_union, mem_inter, mem_Icc, mem_Icc, mem_U]
            by_cases hxr : x ≤ r p
            · exact Or.inl ⟨hx3, hxr⟩
            · refine Or.inr ⟨⟨j, mem_erase.2 ⟨?_, hj⟩, hx1, hx2⟩, by omega, hx4⟩
              rintro rfl
              omega
          have h7 := ihc (by omega) (n - r p) (r p + 1) (by omega) (by omega) (M.erase j0)
            ((erase_subset _ _).trans hM) (by rw [card_erase_of_mem hj0]; omega)
          calc _ ≤ _ := sum_le_sum_of_subset hsub
            _ ≤ ∑ x ∈ Icc p (r p), w x + ∑ x ∈ U a b (M.erase j0) ∩ Icc (r p + 1) n, w x := by
              rw [← sum_union_inter]; exact Nat.le_add_right _ _
            _ ≤ S p - S (r p + 1) + G c (r p + 1) := by
              rw [T.seg hp1 (by omega) h3]; omega
            _ ≤ _ := by rw [hrec]; exact le_max_right _ _
      · have h1 : U a b M ∩ Icc p n = U a b M ∩ Icc (p + 1) n := by
          ext x
          simp only [mem_inter, mem_Icc]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have : x ≠ p := by rintro rfl; exact hU h1
            exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, by omega, h3⟩
        rw [h1]
        refine (ihd (p + 1) (by omega) (by omega) M hM hMc).trans ?_
        rw [hrec]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl

/-! ### program logic -/

@[simp] lemma setVar_var (s : State) (x v y : ℕ) :
    (s.setVar x v).var y = if y = x then v else s.var y := rfl
@[simp] lemma setVar_arr (s : State) (x v : ℕ) : (s.setVar x v).arr = s.arr := rfl
@[simp] lemma setArr_var (s : State) (A i j v : ℕ) : (s.setArr A i j v).var = s.var := rfl
@[simp] lemma setArr_arr (s : State) (A i j v B i' j' : ℕ) :
    (s.setArr A i j v).arr B i' j' = if B = A ∧ i' = i ∧ j' = j then v else s.arr B i' j' := rfl

lemma loop_rule (x : ℕ) (e : Expr) (p : Prog) (s : State) (P : ℕ → State → Prop) (T N : ℕ)
    (hN : e.eval s = N) (h0 : P 0 s)
    (hs : ∀ i < N, ∀ t, P i t →
      P (i + 1) (exec p (t.setVar x i)) ∧ cost p (t.setVar x i) ≤ T) :
    P N (exec (.loop x e p) s) ∧ cost (.loop x e p) s ≤ N * (T + 1) + 1 := by
  subst hN
  have h : ∀ i ≤ e.eval s, P i (rounds (exec p) x s i) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro hi; exact (hs i (by omega) _ (ih (by omega))).1
  refine ⟨h _ le_rfl, ?_⟩
  unfold cost
  have : ∑ i ∈ range (e.eval s), (1 + cost p ((rounds (exec p) x s i).setVar x i)) ≤
      ∑ i ∈ range (e.eval s), (T + 1) := by
    refine sum_le_sum fun i hi => ?_
    have := (hs i (mem_range.1 hi) _ (h i (mem_range.1 hi).le)).2
    omega
  rw [sum_const, card_range, smul_eq_mul] at this
  omega

/-- programs without loops -/
def simple : Prog → Bool
  | .skip => true
  | .set _ _ => true
  | .put _ _ _ _ => true
  | .seq p q => simple p && simple q
  | .ifLt _ _ p q => simple p && simple q
  | .loop _ _ _ => false

def size : Prog → ℕ
  | .seq p q => size p + size q
  | .ifLt _ _ p q => 1 + size p + size q
  | _ => 1

lemma cost_le_size (p : Prog) (h : simple p = true) : ∀ s, cost p s ≤ size p := by
  induction p with
  | skip => intro s; simp [cost, size]
  | set => intro s; simp [cost, size]
  | put => intro s; simp [cost, size]
  | seq p q hp hq =>
    simp only [simple, Bool.and_eq_true] at h
    intro s
    have h1 := hp h.1 s
    have h2 := hq h.2 (exec p s)
    simp only [cost, size]; omega
  | ifLt e f p q hp hq =>
    simp only [simple, Bool.and_eq_true] at h
    intro s
    have h1 := hp h.1 s
    have h2 := hq h.2 s
    simp only [cost, size]; split_ifs <;> omega
  | loop => simp [simple] at h

/-- `t` agrees with `s` on the input variables and on all arrays except `A` -/
def Fr (A : ℕ) (s t : State) : Prop :=
  (∀ x < 3, t.var x = s.var x) ∧ ∀ B, B ≠ A → ∀ i j, t.arr B i j = s.arr B i j

lemma Fr.refl (A : ℕ) (s : State) : Fr A s s := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma Fr.setVar {A : ℕ} {s t : State} (h : Fr A s t) (x v : ℕ) (hx : 3 ≤ x) :
    Fr A s (t.setVar x v) := by
  refine ⟨fun y hy => ?_, h.2⟩
  rw [setVar_var, if_neg (by omega), h.1 y hy]

lemma Fr.setArr {A : ℕ} {s t : State} (h : Fr A s t) (i j v : ℕ) :
    Fr A s (t.setArr A i j v) := by
  refine ⟨h.1, fun B hB i' j' => ?_⟩
  rw [setArr_arr, if_neg (by tauto), h.2 B hB]

open Expr Prog

abbrev vn : Expr := .var 0
abbrev vm : Expr := .var 1
abbrev vk : Expr := .var 2
abbrev vi : Expr := .var 3
abbrev vj : Expr := .var 4
abbrev vp : Expr := .var 5
abbrev vc : Expr := .var 6
abbrev vpos : Expr := .var 7
abbrev vrem : Expr := .var 8
abbrev suc (e : Expr) : Expr := .add e (.num 1)

def body1 : Prog :=
  .ifLt (.get 1 (.num 0) vj) (suc vp)
    (.ifLt vp (suc (.get 1 (.num 1) vj))
      (.ifLt (.get 3 (.num 0) vp) (.get 1 (.num 1) vj)
        (.seq (.put 3 (.num 0) vp (.get 1 (.num 1) vj)) (.put 3 (.num 1) vp vj)) .skip) .skip) .skip

def phase1 : Prog := .loop 3 vn (.seq (.set 5 (suc vi)) (.loop 4 vm body1))

def phase2 : Prog := .loop 3 vn (.seq (.set 5 (.sub vn vi))
  (.put 4 (.num 0) vp (.add (.get 4 (.num 0) (suc vp)) (.get 0 (.num 0) vp))))

abbrev yy : Expr := .add (.sub (.get 4 (.num 0) vp) (.get 4 (.num 0) (suc (.get 3 (.num 0) vp))))
  (.get 5 vc (suc (.get 3 (.num 0) vp)))

def body3 : Prog := .seq (.set 5 (.sub vn vi))
  (.seq (.put 5 (suc vc) vp (.get 5 (suc vc) (suc vp)))
    (.ifLt (.num 0) (.get 3 (.num 0) vp)
      (.ifLt (.get 5 (suc vc) (suc vp)) yy (.put 5 (suc vc) vp yy) .skip) .skip))

def phase3 : Prog := .loop 6 vk (.loop 3 vn body3)

def body4 : Prog := .seq (.set 5 (suc vi))
  (.ifLt vp vpos .skip
    (.ifLt (.get 5 vrem (suc vp)) (.get 5 vrem vp)
      (.seq (.put 2 (.num 0) (.get 3 (.num 1) vp) (.num 1))
        (.seq (.set 7 (suc (.get 3 (.num 0) vp))) (.set 8 (.sub vrem (.num 1)))))
      (.set 7 (suc vp))))

def phase4 : Prog := .seq (.set 7 (.num 1)) (.seq (.set 8 vk) (.loop 3 vn body4))

def body5 : Prog := .ifLt (.get 2 (.num 0) vj) (.num 1)
  (.ifLt (.num 0) vrem (.seq (.put 2 (.num 0) vj (.num 1)) (.set 8 (.sub vrem (.num 1)))) .skip)
  .skip

def phase5 : Prog := .loop 4 vm body5

def prog : Prog := .seq phase1 (.seq phase2 (.seq phase3 (.seq phase4 phase5)))

/-- state of the search for the furthest right end through `p` after `j` intervals -/
def Part (j : ℕ) (a b : ℕ → ℕ) (p R0 J0 : ℕ) : Prop :=
  (R0 = 0 ∧ ∀ i < j, a i ≤ p → ¬ p ≤ b i) ∨
  (J0 < j ∧ a J0 ≤ p ∧ p ≤ R0 ∧ b J0 = R0 ∧ ∀ i < j, a i ≤ p → p ≤ b i → b i ≤ R0)

lemma phase1_spec (s : State) (h3 : ∀ i j, s.arr 3 i j = 0) :
    (Fr 3 s (exec phase1 s) ∧ ∀ p, 1 ≤ p → p ≤ s.var 0 →
      Part (s.var 1) (s.arr 1 0) (s.arr 1 1) p ((exec phase1 s).arr 3 0 p)
        ((exec phase1 s).arr 3 1 p)) ∧
    cost phase1 s ≤ s.var 0 * ((1 + (s.var 1 * (size body1 + 1) + 1)) + 1) + 1 := by
  have key := loop_rule 3 vn (.seq (.set 5 (suc vi)) (.loop 4 vm body1)) s
    (fun i t => Fr 3 s t ∧ (∀ p, 1 ≤ p → p ≤ i →
      Part (s.var 1) (s.arr 1 0) (s.arr 1 1) p (t.arr 3 0 p) (t.arr 3 1 p)) ∧
      ∀ p, i < p → t.arr 3 0 p = 0)
    (1 + (s.var 1 * (size body1 + 1) + 1)) (s.var 0) rfl
    ⟨Fr.refl _ _, fun p h1 h2 => by omega, fun p _ => h3 0 p⟩ ?_
  · exact ⟨⟨key.1.1, key.1.2.1⟩, key.2⟩
  · rintro i hi t ⟨hF, hP, hZ⟩
    set t1 := (t.setVar 3 i).setVar 5 (i + 1) with ht1
    have hF1 : Fr 3 s t1 := (hF.setVar 3 i (by omega)).setVar 5 _ (by omega)
    have inner := loop_rule 4 vm body1 t1
      (fun j u => Fr 3 s u ∧ u.var 5 = i + 1 ∧
        Part j (s.arr 1 0) (s.arr 1 1) (i + 1) (u.arr 3 0 (i + 1)) (u.arr 3 1 (i + 1)) ∧
        ∀ q, q ≠ i + 1 → u.arr 3 0 q = t.arr 3 0 q ∧ u.arr 3 1 q = t.arr 3 1 q)
      (size body1) (s.var 1) (hF1.1 1 (by omega))
      ⟨hF1, by simp [ht1], Or.inl ⟨by simpa [ht1] using hZ (i + 1) (by omega), by omega⟩,
        fun q _ => ⟨rfl, rfl⟩⟩ ?_
    · obtain ⟨⟨h1, h2, h4, h5⟩, hc⟩ := inner
      refine ⟨⟨h1, ?_, ?_⟩, ?_⟩
      · intro p hp1 hp2
        by_cases hp : p = i + 1
        · subst hp; exact h4
        · have := h5 p hp
          show Part _ _ _ _ ((exec (.loop 4 vm body1) t1).arr 3 0 p)
            ((exec (.loop 4 vm body1) t1).arr 3 1 p)
          rw [this.1, this.2]; exact hP p hp1 (by omega)
      · intro p hp
        show (exec (.loop 4 vm body1) t1).arr 3 0 p = 0
        rw [(h5 p (by omega)).1]; exact hZ p (by omega)
      · show 1 + cost (.loop 4 vm body1) t1 ≤ _
        omega
    · rintro j hj u ⟨hG, hu5, hPart, hO⟩
      refine ⟨?_, cost_le_size _ rfl _⟩
      have hG' := hG.setVar 4 j (by omega)
      have ha : u.arr 1 0 j = s.arr 1 0 j := hG.2 1 (by omega) 0 j
      have hb : u.arr 1 1 j = s.arr 1 1 j := hG.2 1 (by omega) 1 j
      unfold Part at hPart ⊢
      simp only [body1, exec, Expr.eval, setVar_var, setVar_arr, hu5, ha, hb]
      norm_num [hu5, hb]
      split_ifs with c1 c2 c3
      · refine ⟨(hG'.setArr _ _ _).setArr _ _ _, by simp [hu5], ?_, ?_⟩
        · right
          simp
          refine ⟨by omega, by omega, fun x hx hx1 hx2 => ?_⟩
          rcases (by omega : x < j ∨ x = j) with hx | hx
          · rcases hPart with h | h
            · exact absurd hx2 (h.2 x hx hx1)
            · have := (h.2.2).2.2 x hx hx1 hx2; omega
          · rw [hx]
        · intro q hq; simpa [hq] using hO q hq
      all_goals
        refine ⟨hG', by simp [hu5], ?_, by simpa using hO⟩
        simp only [setVar_arr]
        rcases hPart with h | h
        · left
          refine ⟨h.1, fun x hx hx1 => ?_⟩
          rcases (by omega : x < j ∨ x = j) with hx | hx
          · have := h.2 x hx hx1; omega
          · subst hx; omega
        · right
          refine ⟨by omega, h.2.1, h.2.2.1, (h.2.2).2.1, fun x hx hx1 hx2 => ?_⟩
          rcases (by omega : x < j ∨ x = j) with hx | hx
          · exact (h.2.2).2.2 x hx hx1 hx2
          · subst hx; omega

lemma phase2_spec (s : State) (h4 : ∀ i j, s.arr 4 i j = 0) :
    (Fr 4 s (exec phase2 s) ∧ ∀ p, 1 ≤ p → p ≤ s.var 0 + 1 →
      (exec phase2 s).arr 4 0 p = ∑ x ∈ Icc p (s.var 0), s.arr 0 0 x) ∧
    cost phase2 s ≤ s.var 0 * (2 + 1) + 1 := by
  have key := loop_rule 3 vn (.seq (.set 5 (.sub vn vi))
      (.put 4 (.num 0) vp (.add (.get 4 (.num 0) (suc vp)) (.get 0 (.num 0) vp)))) s
    (fun i t => Fr 4 s t ∧ t.arr 4 0 (s.var 0 + 1) = 0 ∧
      ∀ p, 1 ≤ p → s.var 0 - i < p → p ≤ s.var 0 + 1 →
      t.arr 4 0 p = ∑ x ∈ Icc p (s.var 0), s.arr 0 0 x) 2 (s.var 0) rfl
    ⟨Fr.refl _ _, h4 _ _, fun p h1 h2 h5 => by
      rw [h4, Icc_eq_empty (by omega), sum_empty]⟩ ?_
  · exact ⟨⟨key.1.1, fun p h1 h2 => key.1.2.2 p h1 (by omega) h2⟩, key.2⟩
  · rintro i hi t ⟨hF, hn, hP⟩
    refine ⟨?_, cost_le_size _ rfl _⟩
    have h0 : t.var 0 = s.var 0 := hF.1 0 (by omega)
    have hw : ∀ x, t.arr 0 0 x = s.arr 0 0 x := hF.2 0 (by omega) 0
    refine ⟨((hF.setVar 3 i (by omega)).setVar 5 _ (by omega)).setArr _ _ _, ?_, ?_⟩
    · simp only [exec, Expr.eval, setVar_var, setVar_arr, setArr_arr]
      norm_num [h0]
      rw [if_neg (by omega)]; exact hn
    · intro p hp1 hp2 hp3
      simp only [exec, Expr.eval, setVar_var, setVar_arr, setArr_arr]
      norm_num [h0, hw]
      by_cases hp : p = s.var 0 - i
      · rw [if_pos hp, ← hp, hP (p + 1) (by omega) (by omega) (by omega)]
        have : Icc p (s.var 0) = insert p (Icc (p + 1) (s.var 0)) := by ext x; simp; omega
        rw [this, sum_insert (by simp)]; omega
      · rw [if_neg hp]; exact hP p hp1 (by omega) hp3

lemma phase3_spec (s : State) (h5 : ∀ i j, s.arr 5 i j = 0) :
    (Fr 5 s (exec phase3 s) ∧ (∀ p, (exec phase3 s).arr 5 0 p = 0) ∧
      (∀ c, (exec phase3 s).arr 5 c (s.var 0 + 1) = 0) ∧
      ∀ c < s.var 2, ∀ p, 1 ≤ p → p ≤ s.var 0 →
        Rec (s.arr 3 0) (s.arr 4 0) ((exec phase3 s).arr 5) c p) ∧
    cost phase3 s ≤ s.var 2 * ((s.var 0 * (size body3 + 1) + 1) + 1) + 1 := by
  have key := loop_rule 6 vk (.loop 3 vn body3) s
    (fun c t => Fr 5 s t ∧ (∀ p, t.arr 5 0 p = 0) ∧ (∀ c, t.arr 5 c (s.var 0 + 1) = 0) ∧
      ∀ c' < c, ∀ p, 1 ≤ p → p ≤ s.var 0 → Rec (s.arr 3 0) (s.arr 4 0) (t.arr 5) c' p)
    (s.var 0 * (size body3 + 1) + 1) (s.var 2) rfl
    ⟨Fr.refl _ _, fun p => h5 _ _, fun _ => h5 _ _, fun _ h => by omega⟩ ?_
  · exact key
  · rintro c hc t ⟨hF, h0, hn, hR⟩
    have inner := loop_rule 3 vn body3 (t.setVar 6 c)
      (fun i u => Fr 5 s u ∧ u.var 6 = c ∧ (∀ p, u.arr 5 0 p = 0) ∧
        (∀ c, u.arr 5 c (s.var 0 + 1) = 0) ∧
        (∀ c' < c, ∀ p, 1 ≤ p → p ≤ s.var 0 → Rec (s.arr 3 0) (s.arr 4 0) (u.arr 5) c' p) ∧
        ∀ p, s.var 0 - i < p → p ≤ s.var 0 → Rec (s.arr 3 0) (s.arr 4 0) (u.arr 5) c p)
      (size body3) (s.var 0) (hF.1 0 (by omega))
      ⟨hF.setVar 6 c (by omega), by simp, h0, hn, hR, fun p _ _ => by omega⟩ ?_
    · obtain ⟨⟨h1, -, h2, h3, h4, h6⟩, hcost⟩ := inner
      refine ⟨⟨h1, h2, h3, fun c' hc' p hp1 hp2 => ?_⟩, hcost⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
      · exact h4 c' h p hp1 hp2
      · subst h; exact h6 p (by omega) hp2
    · rintro i hi u ⟨hG, hu6, g0, gn, gR, gC⟩
      refine ⟨?_, cost_le_size _ rfl _⟩
      have hu0 : u.var 0 = s.var 0 := hG.1 0 (by omega)
      have hr : ∀ x, u.arr 3 0 x = s.arr 3 0 x := hG.2 3 (by omega) 0
      have hS : ∀ x, u.arr 4 0 x = s.arr 4 0 x := hG.2 4 (by omega) 0
      set q := s.var 0 - i with hq
      set v := if 0 < s.arr 3 0 q then max (u.arr 5 (c + 1) (q + 1))
        (s.arr 4 0 q - s.arr 4 0 (s.arr 3 0 q + 1) + u.arr 5 c (s.arr 3 0 q + 1))
        else u.arr 5 (c + 1) (q + 1) with hv
      have hE : Fr 5 s (exec body3 (u.setVar 3 i)) ∧ (exec body3 (u.setVar 3 i)).var 6 = c ∧
          ∀ x y, (exec body3 (u.setVar 3 i)).arr 5 x y =
            if x = c + 1 ∧ y = q then v else u.arr 5 x y := by
        have hG1 := ((hG.setVar 3 i (by omega)).setVar 5 q (by omega)).setArr (c + 1) q
          (u.arr 5 (c + 1) (q + 1))
        simp only [body3, exec, Expr.eval, setVar_var, setVar_arr, setArr_arr, setArr_var]
        norm_num [hu0, hu6, hr, hS, ← hq]
        split_ifs with c1 c2
        · refine ⟨hG1.setArr _ _ _, by simp [hu6], fun x y => ?_⟩
          simp only [setArr_arr, setVar_arr]
          rw [hv, if_pos c1, max_eq_right c2.le]
          split_ifs <;> first | rfl | (exfalso; tauto)
        · refine ⟨hG1, by simp [hu6], fun x y => ?_⟩
          simp only [setArr_arr, setVar_arr]
          rw [hv, if_pos c1, max_eq_left (not_lt.1 c2)]
          split_ifs <;> first | rfl | (exfalso; tauto)
        · refine ⟨hG1, by simp [hu6], fun x y => ?_⟩
          simp only [setArr_arr, setVar_arr]
          rw [hv, if_neg c1]
          split_ifs <;> first | rfl | (exfalso; tauto)
      obtain ⟨e1, e2, e3⟩ := hE
      refine ⟨e1, e2, fun p => ?_, fun x => ?_, fun c' hc' p hp1 hp2 => ?_, fun p hp1 hp2 => ?_⟩
      · rw [e3, if_neg (by omega)]; exact g0 p
      · rw [e3, if_neg (by omega)]; exact gn x
      · have := gR c' hc' p hp1 hp2
        unfold Rec at this ⊢
        have n1 : ¬ (c' + 1 = c + 1 ∧ p = q) := by omega
        have n2 : ¬ (c' + 1 = c + 1 ∧ p + 1 = q) := by omega
        have n3 : ¬ (c' = c + 1 ∧ s.arr 3 0 p + 1 = q) := by omega
        rw [e3, e3, e3, if_neg n1, if_neg n2, if_neg n3]
        exact this
      · by_cases hp : p = q
        · unfold Rec
          have n2 : ¬ (c + 1 = c + 1 ∧ q + 1 = q) := by omega
          have n3 : ¬ (c = c + 1 ∧ s.arr 3 0 q + 1 = q) := by omega
          rw [hp, e3, e3, e3, if_pos ⟨rfl, rfl⟩, if_neg n2, if_neg n3]
        · have := gC p (by omega) hp2
          unfold Rec at this ⊢
          have n1 : ¬ (c + 1 = c + 1 ∧ p = q) := by omega
          have n2 : ¬ (c + 1 = c + 1 ∧ p + 1 = q) := by omega
          have n3 : ¬ (c = c + 1 ∧ s.arr 3 0 p + 1 = q) := by omega
          rw [e3, e3, e3, if_neg n1, if_neg n2, if_neg n3]
          exact this

/-- the marked indices -/
def Mk (m : ℕ) (t : State) : Finset ℕ := (range m).filter fun j => t.arr 2 0 j = 1

lemma Mk_put (m : ℕ) (t t' : State) (j0 : ℕ) (hj : j0 < m)
    (h : ∀ j, t'.arr 2 0 j = if j = j0 then 1 else t.arr 2 0 j) :
    Mk m t' = insert j0 (Mk m t) := by
  ext j
  simp only [Mk, mem_filter, mem_range, mem_insert, h]
  by_cases hjj : j = j0
  · simp [hjj, hj]
  · simp [hjj]

lemma phase4_spec (s : State) (h2 : ∀ i j, s.arr 2 i j = 0)
    (T : Table (s.var 0) (s.var 1) (s.var 2) (s.arr 1 0) (s.arr 1 1) (s.arr 0 0) (s.arr 3 0)
      (s.arr 3 1) (s.arr 4 0) (s.arr 5)) :
    (Fr 2 s (exec phase4 s) ∧ (∀ j, (exec phase4 s).arr 2 0 j ≤ 1) ∧
      (Mk (s.var 1) (exec phase4 s)).card + (exec phase4 s).var 8 = s.var 2 ∧
      s.arr 5 (s.var 2) 1 ≤
        ∑ x ∈ U (s.arr 1 0) (s.arr 1 1) (Mk (s.var 1) (exec phase4 s)), s.arr 0 0 x) ∧
    cost phase4 s ≤ s.var 0 * (size body4 + 1) + 1 + 2 := by
  set s1 := (s.setVar 7 1).setVar 8 (s.var 2) with hs1
  have hF1 : Fr 2 s s1 := ((Fr.refl 2 s).setVar 7 1 (by omega)).setVar 8 _ (by omega)
  have key := loop_rule 3 vn body4 s1
    (fun i t => Fr 2 s t ∧ (∀ j, t.arr 2 0 j ≤ 1) ∧
      (Mk (s.var 1) t).card + t.var 8 = s.var 2 ∧ i + 1 ≤ t.var 7 ∧ t.var 7 ≤ s.var 0 + 1 ∧
      (∀ j ∈ Mk (s.var 1) t, s.arr 1 1 j < t.var 7) ∧
      s.arr 5 (s.var 2) 1 ≤
        ∑ x ∈ U (s.arr 1 0) (s.arr 1 1) (Mk (s.var 1) t), s.arr 0 0 x + s.arr 5 (t.var 8) (t.var 7))
    (size body4) (s.var 0) rfl
    ⟨hF1, fun j => by simp [hs1, h2], by simp [hs1, Mk, h2], by simp [hs1], by simp [hs1],
      by simp [hs1, Mk, h2], by simp [hs1]⟩ ?_
  · obtain ⟨⟨k1, k2, k3, k4, k5, -, k6⟩, hc⟩ := key
    have hE : exec phase4 s = exec (.loop 3 vn body4) s1 := rfl
    have hC : cost phase4 s = 1 + (1 + cost (.loop 3 vn body4) s1) := rfl
    rw [hE, hC]
    refine ⟨⟨k1, k2, k3, ?_⟩, by omega⟩
    have : (exec (.loop 3 vn body4) s1).var 7 = s.var 0 + 1 := by omega
    rw [this, T.gn, add_zero] at k6
    exact k6
  · rintro i hi t ⟨hF, hm1, hcard, hp1, hp2, hbM, hval⟩
    refine ⟨?_, cost_le_size _ rfl _⟩
    have hr : ∀ x, t.arr 3 0 x = s.arr 3 0 x := hF.2 3 (by omega) 0
    have hJ : ∀ x, t.arr 3 1 x = s.arr 3 1 x := hF.2 3 (by omega) 1
    have hG : ∀ c x, t.arr 5 c x = s.arr 5 c x := hF.2 5 (by omega)
    have hF' := (hF.setVar 3 i (by omega)).setVar 5 (i + 1) (by omega)
    simp only [body4, exec, Expr.eval, setVar_var, setVar_arr, setArr_arr, setArr_var]
    norm_num [hr, hJ, hG]
    split_ifs with c1 c2
    · exact ⟨hF', hm1, hcard, by simpa using c1, by simpa using hp2,
        hbM, hval⟩
    · have hpos : t.var 7 = i + 1 := by omega
      set p := i + 1 with hp
      have hrem : t.var 8 ≠ 0 := by
        intro h0; rw [h0, T.g0, T.g0] at c2; omega
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hrem
      have hrec := T.grec c (by omega) p (by omega) (by omega)
      unfold Rec at hrec
      rw [hc, Nat.succ_eq_add_one] at c2 hval
      have hr0 : 0 < s.arr 3 0 p := by
        by_contra h; rw [if_neg h] at hrec; omega
      rw [if_pos hr0] at hrec
      have hGp : s.arr 5 (c + 1) p = s.arr 4 0 p - s.arr 4 0 (s.arr 3 0 p + 1)
          + s.arr 5 c (s.arr 3 0 p + 1) := by
        rcases max_choice (s.arr 5 (c + 1) (p + 1)) (s.arr 4 0 p - s.arr 4 0 (s.arr 3 0 p + 1)
          + s.arr 5 c (s.arr 3 0 p + 1)) with h | h <;> omega
      rcases T.reach p (by omega) (by omega) with h | h
      · omega
      obtain ⟨j1, j2, j3, j4, -⟩ := h
      have hrn := T.r_le (p := p) (by omega) (by omega)
      set t' := (((((t.setVar 3 i).setVar 5 p).setArr 2 0 (s.arr 3 1 p) 1).setVar 7
        (s.arr 3 0 p + 1)).setVar 8 (t.var 8 - 1)) with ht'
      have hM : Mk (s.var 1) t' = insert (s.arr 3 1 p) (Mk (s.var 1) t) :=
        Mk_put _ _ _ _ j1 fun j => by simp [ht']
      have hnot : s.arr 3 1 p ∉ Mk (s.var 1) t := by
        intro h; have := hbM _ h; omega
      have h8 : t'.var 8 = c := by simp [ht', hc]
      have h7 : t'.var 7 = s.arr 3 0 p + 1 := by simp [ht']
      refine ⟨((hF'.setArr _ _ _).setVar 7 _ (by omega)).setVar 8 _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; simp only [ht', setVar_arr, setArr_arr]; split_ifs
        · omega
        · exact hm1 j
      · rw [hM, card_insert_of_notMem hnot, h8]; omega
      · rw [h7]; omega
      · rw [h7]; omega
      · intro j hj
        rw [hM, mem_insert] at hj
        rw [h7]
        rcases hj with hj | hj
        · rw [hj]; omega
        · have := hbM j hj; omega
      · rw [h7, h8, hM]
        have hdis : Disjoint (U (s.arr 1 0) (s.arr 1 1) (Mk (s.var 1) t)) (Icc p (s.arr 3 0 p)) := by
          rw [disjoint_left]
          intro x hx hx2
          obtain ⟨j, hj, -, hx3⟩ := mem_U.1 hx
          have := hbM j hj
          have := (mem_Icc.1 hx2).1
          omega
        have hsub : U (s.arr 1 0) (s.arr 1 1) (Mk (s.var 1) t) ∪ Icc p (s.arr 3 0 p) ⊆
            U (s.arr 1 0) (s.arr 1 1) (insert (s.arr 3 1 p) (Mk (s.var 1) t)) := by
          intro x hx
          rw [mem_U]
          rcases mem_union.1 hx with hx | hx
          · obtain ⟨j, hj, hx⟩ := mem_U.1 hx
            exact ⟨j, mem_insert_of_mem hj, hx⟩
          · rw [mem_Icc] at hx
            exact ⟨_, mem_insert_self _ _, by omega, by omega⟩
        have h9 := sum_le_sum_of_subset (f := s.arr 0 0) hsub
        rw [sum_union hdis, ← T.seg (by omega) (by omega) j3] at h9
        rw [hpos] at hval
        omega
    · have hpos : t.var 7 = i + 1 := by omega
      refine ⟨hF'.setVar 7 _ (by omega), hm1, hcard, by simp, by simp; omega,
        ?_, ?_⟩
      · intro j hj
        have := hbM j hj
        simp; omega
      · rw [hpos] at hval
        have : Mk (s.var 1) (((t.setVar 3 i).setVar 5 (i + 1)).setVar 7 (i + 1 + 1)) =
          Mk (s.var 1) t := rfl
        rw [this]
        simp
        omega

lemma phase5_spec (s : State) (h1 : ∀ j, s.arr 2 0 j ≤ 1)
    (hc : (Mk (s.var 1) s).card + s.var 8 = s.var 2) (hk : s.var 2 ≤ s.var 1) :
    (Mk (s.var 1) s ⊆ Mk (s.var 1) (exec phase5 s) ∧
      (Mk (s.var 1) (exec phase5 s)).card = s.var 2) ∧
    cost phase5 s ≤ s.var 1 * (size body5 + 1) + 1 := by
  have key := loop_rule 4 vm body5 s
    (fun i t => (∀ j, t.arr 2 0 j ≤ 1) ∧ (Mk (s.var 1) t).card + t.var 8 = s.var 2 ∧
      Mk (s.var 1) s ⊆ Mk (s.var 1) t ∧ (0 < t.var 8 → ∀ j < i, j ∈ Mk (s.var 1) t))
    (size body5) (s.var 1) rfl ⟨h1, hc, Subset.rfl, fun _ j hj => by omega⟩ ?_
  · obtain ⟨⟨-, k2, k3, k4⟩, hcost⟩ := key
    refine ⟨⟨k3, ?_⟩, hcost⟩
    show (Mk (s.var 1) (exec (.loop 4 vm body5) s)).card = s.var 2
    by_cases h : 0 < (exec (.loop 4 vm body5) s).var 8
    · have : range (s.var 1) ⊆ Mk (s.var 1) (exec (.loop 4 vm body5) s) := fun j hj =>
        k4 h j (mem_range.1 hj)
      have := card_le_card this
      rw [card_range] at this
      omega
    · omega
  · rintro i hi t ⟨m1, m2, m3, m4⟩
    refine ⟨?_, cost_le_size _ rfl _⟩
    simp only [body5, exec, Expr.eval, setVar_var, setVar_arr, setArr_arr, setArr_var]
    norm_num
    split_ifs with c1 c2
    · set t' := ((t.setVar 4 i).setArr 2 0 i 1).setVar 8 (t.var 8 - 1) with ht'
      have hM : Mk (s.var 1) t' = insert i (Mk (s.var 1) t) :=
        Mk_put _ _ _ _ hi fun j => by simp [ht']
      have hnot : i ∉ Mk (s.var 1) t := by simp [Mk, c1]
      have h8 : t'.var 8 = t.var 8 - 1 := by simp [ht']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j; simp only [ht', setVar_arr, setArr_arr]; split_ifs
        · omega
        · exact m1 j
      · rw [hM, card_insert_of_notMem hnot, h8]; omega
      · rw [hM]; exact m3.trans (subset_insert _ _)
      · intro _ j hj
        rw [hM, mem_insert]
        rcases (by omega : j < i ∨ j = i) with h | h
        · exact Or.inr (m4 c2 j h)
        · exact Or.inl h
    · refine ⟨m1, m2, m3, fun h => ?_⟩
      exact absurd h (by simpa using c2)
    · refine ⟨m1, m2, m3, fun h j hj => ?_⟩
      rcases (by omega : j < i ∨ j = i) with h' | h'
      · exact m4 h j h'
      · have := m1 i
        subst h'
        show j ∈ Mk (s.var 1) t
        simp only [Mk, mem_filter, mem_range]
        exact ⟨hi, by omega⟩

lemma prog_spec (s : State) (hz : ∀ A, 2 ≤ A → ∀ i j, s.arr A i j = 0)
    (hb : ∀ j < s.var 1, s.arr 1 1 j ≤ s.var 0) (hk : s.var 2 ≤ s.var 1) :
    (Mk (s.var 1) (exec prog s)).card = s.var 2 ∧
    (∀ M ⊆ range (s.var 1), M.card = s.var 2 →
      ∑ x ∈ U (s.arr 1 0) (s.arr 1 1) M ∩ Icc 1 (s.var 0), s.arr 0 0 x ≤
        ∑ x ∈ U (s.arr 1 0) (s.arr 1 1) (Mk (s.var 1) (exec prog s)), s.arr 0 0 x) ∧
    cost prog s ≤ 100 * (s.var 0 + 1) * (s.var 1 + 1) := by
  obtain ⟨⟨F1, P1⟩, C1⟩ := phase1_spec s (hz 3 (by omega))
  set s1 := exec phase1 s with e1
  obtain ⟨⟨F2, P2⟩, C2⟩ := phase2_spec s1 (fun i j => by
    rw [F1.2 4 (by omega)]; exact hz 4 (by omega) i j)
  set s2 := exec phase2 s1 with e2
  obtain ⟨⟨F3, P3, P3', P3''⟩, C3⟩ := phase3_spec s2 (fun i j => by
    rw [F2.2 5 (by omega), F1.2 5 (by omega)]; exact hz 5 (by omega) i j)
  set s3 := exec phase3 s2 with e3
  have v2 : ∀ x < 3, s2.var x = s.var x := fun x hx => by rw [F2.1 x hx, F1.1 x hx]
  have v3 : ∀ x < 3, s3.var x = s.var x := fun x hx => by rw [F3.1 x hx, v2 x hx]
  have a0 : s3.arr 0 0 = s.arr 0 0 := by
    ext x; rw [F3.2 0 (by omega), F2.2 0 (by omega), F1.2 0 (by omega)]
  have a1 : s3.arr 1 = s.arr 1 := by
    ext y x; rw [F3.2 1 (by omega), F2.2 1 (by omega), F1.2 1 (by omega)]
  have a3 : s3.arr 3 = s1.arr 3 := by
    ext y x; rw [F3.2 3 (by omega), F2.2 3 (by omega)]
  have a4 : s3.arr 4 = s2.arr 4 := by
    ext y x; rw [F3.2 4 (by omega)]
  have a23 : s2.arr 3 = s1.arr 3 := by
    ext y x; rw [F2.2 3 (by omega)]
  have T : Table (s3.var 0) (s3.var 1) (s3.var 2) (s3.arr 1 0) (s3.arr 1 1) (s3.arr 0 0) (s3.arr 3 0)
      (s3.arr 3 1) (s3.arr 4 0) (s3.arr 5) := by
    rw [v3 0 (by omega), v3 1 (by omega), v3 2 (by omega), a0, a1, a3, a4]
    rw [v2 0 (by omega), v2 2 (by omega), a23] at P3''
    rw [v2 0 (by omega)] at P3'
    refine ⟨hb, P1, ?_, P3, P3', P3''⟩
    intro p h1 h2
    rw [F1.1 0 (by omega)] at P2
    rw [P2 p h1 h2]
    exact sum_congr rfl fun x _ => F1.2 0 (by omega) 0 x
  obtain ⟨⟨F4, P4, P4', P4''⟩, C4⟩ := phase4_spec s3 (fun i j => by
    rw [F3.2 2 (by omega), F2.2 2 (by omega), F1.2 2 (by omega)]; exact hz 2 (by omega) i j) T
  set s4 := exec phase4 s3 with e4
  have v4 : ∀ x < 3, s4.var x = s.var x := fun x hx => by rw [F4.1 x hx, v3 x hx]
  obtain ⟨⟨P5, P5'⟩, C5⟩ := phase5_spec s4 P4
    (by rw [v4 1 (by omega), v4 2 (by omega), ← v3 1 (by omega), ← v3 2 (by omega)]; exact P4')
    (by rw [v4 1 (by omega), v4 2 (by omega)]; exact hk)
  have hE : exec prog s = exec phase5 s4 := rfl
  have hC : cost prog s = cost phase1 s + (cost phase2 s1 + (cost phase3 s2 +
    (cost phase4 s3 + cost phase5 s4))) := rfl
  rw [hE, hC]
  rw [v4 1 (by omega)] at P5 P5'
  rw [v4 2 (by omega)] at P5'
  refine ⟨P5', ?_, ?_⟩
  · intro M hM hMc
    have h1 := T.upper (s3.var 2) le_rfl (s3.var 0) 1 (by omega) le_rfl M
      (by rwa [v3 1 (by omega)]) (by rw [v3 2 (by omega)]; exact hMc.le)
    have h2 := h1.trans P4''
    rw [a0, a1, v3 0 (by omega), v3 1 (by omega)] at h2
    refine h2.trans (sum_le_sum_of_subset ?_)
    exact biUnion_subset_biUnion_of_subset_left _ P5
  · have b1 : size body1 = 8 := rfl
    have b3 : size body3 = 7 := rfl
    have b4 : size body4 = 8 := rfl
    have b5 : size body5 = 6 := rfl
    rw [b1] at C1
    rw [b3, v2 0 (by omega), v2 2 (by omega)] at C3
    rw [F1.1 0 (by omega)] at C2
    rw [b4, v3 0 (by omega)] at C4
    rw [b5, v4 1 (by omega)] at C5
    have hkn : s.var 2 * s.var 0 ≤ s.var 1 * s.var 0 := Nat.mul_le_mul_right _ hk
    nlinarith [Nat.zero_le (s.var 0 * s.var 1)]

end MaxK

namespace MaxK
open Finset OMA.S_mo_229999_c2

lemma final (n : ℕ) (I : List (ℕ × ℕ)) (k : ℕ) (w : ℕ → ℕ)
    (hnd : I.Nodup) (hI : ∀ p ∈ I, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) (hk : k ≤ I.length) :
    selected I (exec prog (input n I k w)) ⊆ I.toFinset ∧
    (selected I (exec prog (input n I k w))).card = k ∧
    (∀ R' ⊆ I.toFinset, R'.card = k →
      ∑ x ∈ covered R', w x ≤ ∑ x ∈ covered (selected I (exec prog (input n I k w))), w x) ∧
    ((∀ x ∈ Finset.Icc 1 n, w x = 1) → ∀ R' ⊆ I.toFinset, R'.card = k →
      (covered R').card ≤ (covered (selected I (exec prog (input n I k w)))).card) ∧
    cost prog (input n I k w) ≤ 100 * (n + 1) * (I.length + 1) ∧
    cost prog (input n I k w) ≤ 100 * (n + 1) ^ 3 := by
  set s := input n I k w with hs
  set g : ℕ → ℕ × ℕ := fun j => I.getD j (0, 0) with hg
  have hgI : ∀ j < I.length, g j ∈ I := by
    intro j hj
    simp only [hg, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hinj : Set.InjOn g (range I.length : Set ℕ) := by
    intro i hi j hj h
    have hi' : i < I.length := by simpa using hi
    have hj' : j < I.length := by simpa using hj
    simp only [hg, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at h
    exact (hnd.getElem_inj_iff).1 h
  have ha : s.arr 1 0 = fun j => (g j).1 := by ext j; simp [hs, input, hg]
  have hb : s.arr 1 1 = fun j => (g j).2 := by ext j; simp [hs, input, hg]
  have hw : ∀ x ∈ Icc 1 n, s.arr 0 0 x = w x := by
    intro x hx
    rw [mem_Icc] at hx
    simp [hs, input, hx]
  have hv0 : s.var 0 = n := rfl
  have hv1 : s.var 1 = I.length := rfl
  have hv2 : s.var 2 = k := rfl
  obtain ⟨p1, p2, p3⟩ := prog_spec s
    (fun A hA i j => by
      have h0 : A ≠ 0 := by omega
      have h1 : A ≠ 1 := by omega
      simp [hs, input, h0, h1])
    (fun j hj => by rw [hb]; exact (hI _ (hgI j hj)).2.2) hk
  rw [hv1, hv2] at p1
  rw [hv0, hv1, hv2] at p2
  rw [hv0, hv1] at p3
  have hU : ∀ M : Finset ℕ, U (s.arr 1 0) (s.arr 1 1) M = covered (M.image g) := by
    intro M
    rw [ha, hb]
    unfold U covered
    rw [image_biUnion]
  have hcov : ∀ R' ⊆ I.toFinset, covered R' ⊆ Icc 1 n := by
    intro R' hR' x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.1 hx
    have := hI p (List.mem_toFinset.1 (hR' hp))
    rw [mem_Icc] at hx ⊢
    omega
  have hsel : selected I (exec prog s) = (Mk I.length (exec prog s)).image g := rfl
  have hMsub : Mk I.length (exec prog s) ⊆ range I.length := filter_subset _ _
  have hselI : selected I (exec prog s) ⊆ I.toFinset := by
    rw [hsel]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    exact List.mem_toFinset.2 (hgI j (mem_range.1 (hMsub hj)))
  have hopt : ∀ R' ⊆ I.toFinset, R'.card = k →
      ∑ x ∈ covered R', w x ≤ ∑ x ∈ covered (selected I (exec prog s)), w x := by
    intro R' hR' hcard
    set M := (range I.length).filter fun j => g j ∈ R' with hM
    have hMR : M.image g = R' := by
      ext p
      simp only [mem_image, hM, mem_filter, mem_range]
      constructor
      · rintro ⟨j, ⟨-, h⟩, rfl⟩; exact h
      · intro hp
        obtain ⟨j, hj, h⟩ := List.getElem_of_mem (List.mem_toFinset.1 (hR' hp))
        have : g j = p := by simp only [hg, List.getD_eq_getElem _ _ hj]; exact h
        exact ⟨j, ⟨hj, by rwa [this]⟩, this⟩
    have hMc : M.card = k := by
      rw [← hcard, ← hMR, card_image_of_injOn]
      exact hinj.mono (by exact_mod_cast filter_subset _ _)
    have h := p2 M (filter_subset _ _) hMc
    rw [hU, hU, hMR, inter_eq_left.2 (hcov R' hR'), ← hsel] at h
    rw [sum_congr rfl fun x hx => hw x (hcov _ hR' hx),
      sum_congr rfl fun x hx => hw x (hcov _ hselI hx)] at h
    exact h
  have hlen : I.length ≤ n * n := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : I.toFinset ⊆ Icc 1 n ×ˢ Icc 1 n := by
      intro p hp
      have := hI p (List.mem_toFinset.1 hp)
      rw [mem_product, mem_Icc, mem_Icc]; omega
    simpa using card_le_card this
  refine ⟨hselI, ?_, hopt, ?_, p3, p3.trans ?_⟩
  · rw [hsel, card_image_of_injOn (hinj.mono (by exact_mod_cast hMsub))]; exact p1
  · intro h1 R' hR' hcard
    have h := hopt R' hR' hcard
    rw [sum_congr rfl fun x hx => h1 x (hcov _ hR' hx),
      sum_congr rfl fun x hx => h1 x (hcov _ hselI hx)] at h
    simpa using h
  · have : I.length + 1 ≤ (n + 1) ^ 2 := by nlinarith
    calc 100 * (n + 1) * (I.length + 1) ≤ 100 * (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = _ := by ring

end MaxK

theorem OMA.solution : type_of% @OMA.S_mo_229999_c2.main := ⟨MaxK.prog, 100, MaxK.final⟩
