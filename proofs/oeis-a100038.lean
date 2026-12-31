import OMAStatements.S_oeis_a100038
import Mathlib

namespace OMA.A100038Proof

open OMA.S_oeis_a100038

/-! ## Block starts `P k = 2k^2 + k + 1` and the block contents `g k r = b (P k + r)` -/

def P (k : ℕ) : ℕ := 2 * k ^ 2 + k + 1

lemma P_succ (k : ℕ) : P (k + 1) = P k + 4 * k + 3 := by unfold P; ring

def g (k r : ℕ) : ℕ :=
  if r = 0 then 1
  else if r = 1 then 2 * k + 2
  else if r = 2 then 2 * k + 1
  else if r = 3 then 2 * k + 3
  else if r % 2 = 0 then (if r % 4 = 0 then 2 * k + 2 else 2 * k + 3)
  else 2 * k + 1 - (r - 3) / 2

lemma nextTerm_eq (l : List ℕ) (x w : ℕ) (hx : l.getLastD 0 = x) (hw1 : 1 ≤ w) (hwx : w ≠ x)
    (hnew : ¬ IsAdj l x w)
    (hbet : ∀ y, 1 ≤ y → y ≠ x → ((w < y ∧ y < x) ∨ (x < w ∧ y < w)) → IsAdj l x y) :
    nextTerm l = w := by
  unfold nextTerm
  rw [hx]
  split_ifs with h
  · have hwx' : w < x := by
      by_contra hc
      obtain ⟨y, hy1, hyx, hyn⟩ := h
      exact hyn (hbet y hy1 (by omega) (Or.inr ⟨by omega, by omega⟩))
    apply IsGreatest.csSup_eq
    refine ⟨⟨hw1, hwx', hnew⟩, ?_⟩
    rintro y ⟨hy1, hyx, hyn⟩
    by_contra hc
    exact hyn (hbet y hy1 (by omega) (Or.inl ⟨by omega, hyx⟩))
  · have hxw : x < w := by
      by_contra hc
      exact h ⟨w, hw1, by omega, hnew⟩
    apply IsLeast.csInf_eq
    refine ⟨⟨hxw, hnew⟩, ?_⟩
    rintro y ⟨hxy, hyn⟩
    by_contra hc
    exact hyn (hbet y (by omega) (by omega) (Or.inr ⟨hxw, by omega⟩))

lemma len (n) : (pre n).length = n := by
  induction n <;> simp_all [pre]

lemma get (i n x) : (pre n)[i]? = some x ↔ i < n ∧ b (i+1)=x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre,List.getElem?_append,len]
    split
    · rw [ih]; omega
    by_cases h : i=n
    · subst i; simp [b,pre]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp; omega

-- At a block boundary the edges traversed form a complete graph.
structure At (n x : ℕ) (E : ℕ → ℕ → Prop) : Prop where
  pos : 0 < n
  num : b n=x
  adj : ∀ i j, 0 < i → 0 < j → i≠j → (IsAdj (pre n) i j ↔ E i j)

lemma move (z) {n x} {E : ℕ → ℕ → Prop} (h : At n x E)
    (ok : ∀ y, 0 < x ∧ 0 < z ∧ z≠x ∧ ¬ E x z ∧
      (0 < y → y≠x → (z < y ∧ y < x ∨ x < z ∧ y < z) → E x y)) :
    At (n+1) z (fun i j => E i j ∨ i=x ∧ j=z ∨ i=z ∧ j=x) := by
  obtain ⟨hx,hz,ne,fr,_⟩ := ok 0
  have hn := h.pos
  have bn := h.num
  have v : b (n+1) = z := by
    simp [b,pre,hn.ne']
    apply nextTerm_eq _ x z bn hz ne
    · rwa [h.adj _ _ hx hz ne.symm]
    exact fun y a b c => (h.adj _ _ hx a b.symm).mpr ((ok y).2.2.2.2 a b c)
  refine ⟨by omega,v,?_⟩
  intro i j a b c
  rw [← h.adj i j a b c]
  simp only [IsAdj,get]
  constructor
  · rintro ⟨t,r⟩
    by_cases p : t+1=n
    · rw [p,bn,v] at r
      grind
    exact .inl ⟨t,by grind⟩
  rintro (⟨t,r⟩|r|r)
  · exact ⟨t,by grind⟩
  all_goals exact ⟨n-1,by rw [show n-1+1=n by omega,bn,v]; grind⟩

def Full (k : ℕ) := At (P k) 1 fun i j => i≤2*k+1 ∧ j≤2*k+1

lemma start : Full 0 := by
  refine ⟨by decide,by simp [b,P,pre],?_⟩
  intro i j l h p
  simp [P,IsAdj,get]
  <;> omega

-- After returning to 1, the walk introduces the two new vertices
-- and visits the old vertices in decreasing order, alternating sides.
def E (k m i j : ℕ) := i≤2*k+3 ∧ j≤2*k+3 ∧
  (i≤2*k+1 ∧ j≤2*k+1 ∨ m < i ∧ m < j ∨ i=1 ∧ j=2*k+2 ∨ i=2*k+2 ∧ j=1)

def side (k t : ℕ) := 2*k+2+t%2

set_option maxHeartbeats 1500000 in
lemma block (k) (hk : 1 ≤ k) (h : Full k) :
    Full (k+1) ∧ ∀ r, r ≤ 4*k+3 → b (P k + r) = g k r := by
  unfold Full at h
  have h1 := move (2*k+2) h (by intro; omega)
  have h2 := move (2*k+1) h1 (by intro; omega)
  have h3 := move (2*k+3) h2 (by intro; omega)
  have h4 := move (2*k+2) h3 (by intro; omega)
  have tail (t) (ht : t < 2*k) :
      At (P k + 4 + 2*t) (side k t) (E k (2*k-t)) := by
    induction t with
    | zero =>
      refine ⟨h4.pos,h4.num,?_⟩
      intro i j l r p
      rw [show P k+4+2*0=P k+4 by omega,h4.adj i j l r p]
      unfold E; omega
    | succ t ih =>
      have a := move (2*k-t) (ih (by omega)) (by intro; unfold E side; omega)
      have c := move (side k (t+1)) a (by intro; unfold E side; omega)
      rw [show P k+4+2*(t+1) = P k+4+2*t+1+1 by omega]
      refine ⟨c.pos,c.num,?_⟩
      intro i j l r p
      rw [c.adj i j l r p]
      unfold E side; omega
  have down (t) (ht : t < 2*k) := move (2*k-t) (tail t ht) (by intro; unfold E side; omega)
  constructor
  · have d := down (2*k-1) (by omega)
    rw [show P k+4+2*(2*k-1)+1=P (k+1) by rw [P_succ];omega,
      show 2*k-(2*k-1)=1 by omega] at d
    refine ⟨d.pos,d.num,?_⟩
    intro i j l r p
    rw [d.adj i j l r p]
    unfold E side; omega
  intro r hr
  unfold g
  split_ifs
  · subst r; exact h.num
  · subst r; exact h1.num
  · subst r; exact h2.num
  · subst r; exact h3.num
  · have e := (tail ((r-4)/2) (by omega)).num
    rw [show P k+4+2*((r-4)/2)=P k+r by omega] at e
    unfold side at e; omega
  · have e := (tail ((r-4)/2) (by omega)).num
    rw [show P k+4+2*((r-4)/2)=P k+r by omega] at e
    unfold side at e; omega
  have e := (down ((r-5)/2) (by omega)).num
  rw [show P k+4+2*((r-5)/2)+1=P k+r by omega] at e
  omega

lemma first : b 1=1 ∧ b 2=2 ∧ b 3=3 ∧ Full 1 := by
  have h := start
  unfold Full at h
  have u := move 2 h (by intro; omega)
  have v := move 3 u (by intro; omega)
  have w := move 1 v (by intro; omega)
  refine ⟨h.num,u.num,v.num,w.pos,w.num,?_⟩
  intro i j l r p
  change IsAdj (pre (P 0+1+1+1)) i j ↔ _
  rw [w.adj i j l r p]; omega

lemma b_blk (k r) (hk : 1 ≤ k) (hr : r ≤ 4*k+3) : b (P k+r) = g k r := by
  have H (k) (p : 1 ≤ k) : Full k := by
    induction k, p using Nat.le_induction with
    | base => exact first.2.2.2
    | succ n hn ih => exact (block n hn ih).1
  exact (block k hk (H k hk)).2 r hr

open Classical in
lemma initial : s 1 = 11 := by
  obtain ⟨v1,v2,v3,h⟩ := first
  have v4 : b 4=1 := h.num
  have v : b 11=1 := by
    have e := b_blk 1 7 le_rfl (by decide)
    exact e
  have zero : b 0=0 := rfl
  have cnt : Nat.count (fun m => b m=1) 11 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    have f : (Finset.range 11).filter (fun m => b m=1) = {1,4} := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
      by_cases p : 4 ≤ m ∧ m < 11
      · obtain ⟨r,rfl⟩ : ∃ r, m=P 1+r := ⟨m-4,by change m=4+(m-4); omega⟩
        change 4 ≤ 4+r ∧ 4+r<11 at p
        rw [b_blk 1 r le_rfl (by omega)]
        change 4+r<11 ∧ g 1 r=1 ↔ 4+r=1 ∨ 4+r=4
        unfold g; split_ifs <;> omega
      grind
    rw [f]; rfl
  have h := Nat.nth_count (p := fun m => b m=1) v
  rw [cnt] at h
  rw [s,if_pos rfl]
  exact h

lemma next_occ (p q v : ℕ) (hpq : p < q) (hq : b q = v) (hne : ∀ m, p < m → m < q → b m ≠ v) :
    sInf {m : ℕ | p < m ∧ b m = v} = q := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hpq, hq⟩, ?_⟩
  rintro m ⟨h1, h2⟩
  by_contra hc
  exact hne m h1 (by omega) h2

lemma formula (k : ℕ) : s (k+1) = P (k+1) + (2*k+7) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [s,if_neg (by omega),ih,show k+1+1=k+1+1 by omega]
    have e := P_succ (k+1)
    apply next_occ
    · omega
    · rw [b_blk (k+1+1) _ (by omega) (by omega)]
      unfold g; split_ifs <;> first | contradiction | omega
    intro m l u
    by_cases p : m < P (k+1+1)
    · obtain ⟨r,rfl⟩ : ∃ r, m=P (k+1)+r := ⟨m-P (k+1),by omega⟩
      rw [b_blk (k+1) r (by omega) (by omega)]
      unfold g; split_ifs <;> omega
    obtain ⟨r,rfl⟩ : ∃ r, m=P (k+1+1)+r := ⟨m-P (k+1+1),by omega⟩
    rw [b_blk (k+1+1) r (by omega) (by omega)]
    unfold g; split_ifs <;> omega

end OMA.A100038Proof

open OMA.A100038Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a100038.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [formula]
  unfold P
  ring
