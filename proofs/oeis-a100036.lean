import OMAStatements.S_oeis_a100036
import Mathlib

namespace OMA.A100036Proof

open OMA.S_oeis_a100036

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

lemma bound (k m) (hk : 1 ≤ k) (hm : 1 ≤ m) (le : m ≤ P k) : b m ≤ 2*k+1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨a,b,c,h⟩ := first
    have d := h.num
    change m ≤ 4 at le
    change OMA.S_oeis_a100036.b 4 = 1 at d
    interval_cases m <;> omega
  | succ k hk ih =>
    by_cases h : m ≤ P k
    · have := ih h; omega
    rw [P_succ] at le
    obtain ⟨r,rfl⟩ : ∃ r, m = P k+r := ⟨m-P k,by omega⟩
    rw [b_blk k r hk (by omega)]
    unfold g; split_ifs <;> omega

lemma both (k) (hk : 1 ≤ k) :
    a (2*k+2) = P k + 1 ∧ a (2*k+3) = P k + 3 := by
  have u := b_blk k 1 hk (by omega)
  have v := b_blk k 2 hk (by omega)
  have w := b_blk k 3 hk (by omega)
  simp [g] at u v w
  constructor <;> apply IsLeast.csInf_eq
  · refine ⟨⟨by omega,u⟩,?_⟩
    rintro m ⟨l,r⟩
    by_contra! h
    have := bound k m hk l (by omega)
    omega
  refine ⟨⟨by omega,w⟩,?_⟩
  rintro m ⟨l,r⟩
  by_cases p : m ≤ P k
  · have := bound k m hk l p; omega
  grind

lemma sum_succ (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n + 1), d i = ∑ i ∈ Finset.Icc 1 n, d i + d (n + 1) :=
  Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega) d

lemma d_even (i : ℕ) (h5 : 5 ≤ i) (h : i % 2 = 0) : d i = 2 * i - 7 := by
  unfold d; split_ifs <;> omega

lemma d_odd (i : ℕ) (h5 : 5 ≤ i) (h : i % 2 = 1) : d i = 2 := by
  unfold d; split_ifs <;> omega

/-- The partial sums at the two block markers: `S (2k+4) = P (k+1) + 1` and `S (2k+5) = P (k+1) + 3`. -/
lemma sum_main (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k + 4), d i = P (k + 1) + 1 ∧
    ∑ i ∈ Finset.Icc 1 (2 * k + 5), d i = P (k + 1) + 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 4 = 2 * k + 5 + 1 by ring,
      show 2 * (k + 1) + 5 = 2 * k + 5 + 1 + 1 by ring,
      sum_succ (2 * k + 5 + 1), sum_succ (2 * k + 5), ih.2,
      d_even (2 * k + 5 + 1) (by omega) (by omega), d_odd (2 * k + 5 + 1 + 1) (by omega) (by omega)]
    have hP := P_succ (k + 1)
    constructor <;> omega

lemma a_small (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) : a n = n := by
  obtain ⟨e,f,g,_⟩ := first
  have h (m) (m1 : 1 ≤ m) (m3 : m ≤ 3) : b m = m := by interval_cases m <;> omega
  apply IsLeast.csInf_eq
  refine ⟨⟨h1,h n h1 h3⟩,?_⟩
  rintro m ⟨p,q⟩
  grind

lemma a_formula (n : ℕ) (hn : 1 ≤ n) : a n = ∑ i ∈ Finset.Icc 1 n, d i := by
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h3 | h4
  · rw [a_small n hn h3]
    interval_cases n <;> decide
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 4 ∨ n = 2 * k + 5 := ⟨(n - 4) / 2, by omega⟩
    · rw [(sum_main k).1, show 2 * k + 4 = 2 * (k + 1) + 2 by ring]
      exact (both (k+1) (by omega)).1
    · rw [(sum_main k).2, show 2 * k + 5 = 2 * (k + 1) + 3 by ring]
      exact (both (k+1) (by omega)).2

end OMA.A100036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a100036.main := by
  intro n hn
  exact OMA.A100036Proof.a_formula n hn
