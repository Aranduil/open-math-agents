import OMAStatements.S_oeis_a358339_c2

-- Reduction oeis-a358339-c2.R2 of A358339, Conjecture 1, on the corrected distance recursion.
-- Credit: @minimumnz
/-!
# Strict growth at bounded distance from mate

Source: https://oeis.org/A358339, Conjecture 1. The corrected statement
is by @journeyseeker29-dotcom. The choice of distant edges and the
use of a missed orbit follow @chaselario in the earlier one-ply case.
See @doncan-orozco on the issue of new flights on the larger board.

Theorem RookStrip.wide proves strict growth for every n ≥ k+12.
It does not assume that the layer on the larger board is nonempty.

* edge_test and extra_file supply a position at the required distance
  with the rook on the last file and the defender in the left half.
* pursuit bounds king separation by counting only White moves. Black
  can choose a reply in a prescribed two-by-two square when the kings
  are far apart. This saves a factor of two in the size threshold.
* axis_step treats the two most distant old cells as interchangeable
  with the three most distant new cells. compare_game and shift_mate
  transport the minimax recursion, including all quicker mates, in
  both directions. No new option of the sliding rook is overlooked.
* wide recovers the old orbits, and excludes the extra file position
  from every enlarged orbit.

The finite-width band k ≤ n < k+12 and the long games k > n remain open.
-/

open OMA.S_oeis_a358339_c2

namespace OMA.R_oeis_a358339_c2_R2

namespace RookStrip

/- On a rank or file a blocker must be a distinct point in the closed
rectangle. This formulation does not compare the order of the endpoints. -/
set_option maxHeartbeats 1800000 in
lemma slide_box (f : ℤ × ℤ → Prop) (r s : ℤ × ℤ) :
    Slide f r s ↔ r ≠ s ∧ (r.1 = s.1 ∨ r.2 = s.2) ∧
      ∀ z, f z → z ≠ r → z ≠ s →
        (z.1 < r.1 ∧ z.1 < s.1) ∨ (r.1 < z.1 ∧ s.1 < z.1) ∨
        (z.2 < r.2 ∧ z.2 < s.2) ∨ (r.2 < z.2 ∧ s.2 < z.2) := by
  constructor
  · rintro ⟨d,hd,k,hk,rfl,clear⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;>
      simp only [mul_one,mul_zero,mul_neg,add_zero,ne_eq,Prod.ext_iff] at clear ⊢ <;>
      refine ⟨by omega,by simp,?_⟩ <;>
      intro z hz hr hs <;> by_contra h
    · apply clear (z.1-r.1).toNat (by omega) (by omega)
      convert hz using 1
      ext <;> omega
    · apply clear (r.1-z.1).toNat (by omega) (by omega)
      convert hz using 1
      ext <;> omega
    · apply clear (z.2-r.2).toNat (by omega) (by omega)
      convert hz using 1
      ext <;> omega
    · apply clear (r.2-z.2).toNat (by omega) (by omega)
      convert hz using 1
      ext <;> omega
  · rintro ⟨ne,e,good⟩
    simp only [ne_eq,Prod.ext_iff] at ne good
    have split : (r.1 < s.1 ∧ r.2 = s.2) ∨ (s.1 < r.1 ∧ r.2 = s.2) ∨
      (r.2 < s.2 ∧ r.1 = s.1) ∨ (s.2 < r.2 ∧ r.1 = s.1) := by omega
    rcases split with h|h|h|h
    · refine ⟨(1,0),by simp [dirs],(s.1-r.1).toNat, by omega,?_,?_⟩
      · simp only [Prod.ext_iff,mul_one,mul_zero,add_zero]
        omega
      · intro j hj hjk hz
        simp only [mul_one,mul_zero,add_zero] at hz
        have := good _ hz (by omega) (by omega)
        omega
    · refine ⟨(-1,0),by simp [dirs],(r.1-s.1).toNat, by omega,?_,?_⟩
      · simp only [Prod.ext_iff,mul_one,mul_neg,mul_zero,add_zero]
        omega
      · intro j hj hjk hz
        simp only [mul_one,mul_neg,mul_zero,add_zero] at hz
        have := good _ hz (by omega) (by omega)
        omega
    · refine ⟨(0,1),by simp [dirs],(s.2-r.2).toNat, by omega,?_,?_⟩
      · simp only [Prod.ext_iff,mul_one,mul_zero,add_zero]
        omega
      · intro j hj hjk hz
        simp only [mul_one,mul_zero,add_zero] at hz
        have := good _ hz (by omega) (by omega)
        omega
    · refine ⟨(0,-1),by simp [dirs],(r.2-s.2).toNat, by omega,?_,?_⟩
      · simp only [Prod.ext_iff,mul_one,mul_neg,mul_zero,add_zero]
        omega
      · intro j hj hjk hz
        simp only [mul_one,mul_neg,mul_zero,add_zero] at hz
        have := good _ hz (by omega) (by omega)
        omega

lemma lines {w r b : ℤ × ℤ} (h : Attacked w r b) :
    r ≠ b ∧ (r.1 = b.1 ∨ r.2 = b.2) := by
  have hh := (slide_box _ _ _).mp h
  exact ⟨hh.1, hh.2.1⟩

lemma zero_slides {w r b : ℤ × ℤ} (h : r ≠ b) (hY : r.2 = b.2) (hW : w.2 ≠ b.2) :
    Attacked w r b := by
  refine (slide_box _ _ _).mpr ⟨h, Or.inr hY, ?_⟩
  rintro z rfl _ _
  omega

lemma mono {n k l : ℕ} {p : Pos} (e : k ≤ l) (h : MateIn n k p) : MateIn n l p := by
  induction e with
  | refl => exact h
  | step _ ih => rw [MateIn]; exact Or.inl ih


/- A position far from three edges has only the bottom edge available.
These two necessary conditions are closed under the minimax recursion.
The winning side is White, with coordinates w,v for the king, r,s for
the rook. Black's king is on x,y. -/

set_option maxHeartbeats 3000000 in
lemma trap {w v r s x y : ℤ} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (sep : w < x-1 ∨ x+1 < w ∨ v < y-1 ∨ y+1 < v)
    (test : ∀ i j : ℤ, x-1 ≤ i → i ≤ x+1 → y-1 ≤ j → j ≤ y+1 → 0 ≤ j →
      (i ≠ x ∨ j ≠ y) →
      (w < i-1 ∨ i+1 < w ∨ v < j-1 ∨ j+1 < v) →
      ((r ≠ i ∧ s ≠ j) ∨ (r = i ∧ s = j)) →
      (r ≠ i ∨ s ≠ j) ∧ j = 0 ∧
        (s = 1 → w = i ∨ (w+r = 2*i ∧ (w = i-1 ∨ w = i+1)))) :
    y = 0 ∧ v = 2 ∧ s ≠ 1 ∧
      (w = x ∨ ((w = x-1 ∨ w = x+1) ∧ r+w = 2*x ∧ 2 ≤ s)) := by
  have up := test x (y+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ul := test (x-1) (y+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ur := test (x+1) (y+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have lt := test (x-1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have rt := test (x+1) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have close : x-1 ≤ w ∧ w ≤ x+1 := by
    by_contra bad
    rcases le_or_gt w x with hl|hr
    · have t := rt (by omega)
      have u := ur (by omega)
      have a := up (by omega)
      clear lt ul rt ur up test
      omega
    · have t := lt (by omega)
      have u := ul (by omega)
      have a := up (by omega)
      clear rt ur lt ul up test
      omega
  have vd : v < y-1 ∨ y+1 < v := by omega
  have l := lt (by omega)
  have a := rt (by omega)
  have row : s ≠ y → y = 0 := by
    clear up ul ur test lt rt
    omega
  have fl : s = 1 → y = 0 → w = x := by
    intro hs1 hy0
    subst s y
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have q := ur (by omega)
      clear up ul test lt rt
      omega
    · have q := ul (by omega)
      clear up ur test lt rt
      omega
  have safe : s = 1 → y ≠ 0 := by
    intro h e
    have := fl h e
    clear up ul ur test lt rt
    omega
  have top : s ≠ y+1 → v = y+2 ∧
      (w = x ∨ ((w = x-1 ∨ w = x+1) ∧ r+w = 2*x)) := by
    intro h
    clear test lt rt l a fl safe
    omega
  by_cases e : y = 0
  · have sk : s ≠ 1 := by omega
    have tt := top (by omega)
    clear test lt rt ul ur up
    omega
  · have sy : s = y := by omega
    have tt := top (by omega)
    have dl := test (x-1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have dr := test (x+1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    clear up ul ur test lt rt top
    omega


lemma split_win {n k : ℕ} {w r b : ℤ × ℤ} {t : Bool}
    (h : MateIn n k ⟨w,r,b,t⟩) :
    (t = false ∧ Attacked w r b ∧ ¬ ∃ u, BMove n w r b u) ∨
    (∃ j < k, t = true ∧ ∃ a c, WMove n w r b a c ∧ MateIn n j ⟨a,c,b,false⟩) ∨
    (∃ j < k, t = false ∧ (∃ u, BMove n w r b u ∧ u ≠ r) ∧
      ∀ u, BMove n w r b u → u ≠ r ∧ MateIn n j ⟨w,r,u,true⟩) := by
  induction k with
  | zero => left; simpa [MateIn] using h
  | succ k ih =>
    rw [MateIn] at h
    rcases h with he|a|a
    · rcases ih he with m|⟨j,e,v⟩|⟨j,e,v⟩
      · exact Or.inl m
      · exact Or.inr (Or.inl ⟨j, by omega,v⟩)
      · exact Or.inr (Or.inr ⟨j, by omega,v⟩)
    · exact Or.inr (Or.inl ⟨k, by omega,a⟩)
    · exact Or.inr (Or.inr ⟨k, by omega,by simpa using a⟩)

lemma clearance {w b : ℤ × ℤ} (ne : w ≠ b) (na : ¬ KAdj w b) :
    w.1 < b.1-1 ∨ b.1+1 < w.1 ∨ w.2 < b.2-1 ∨ b.2+1 < w.2 := by
  by_contra c
  exact na ⟨ne, by rw [abs_le]; omega,by rw [abs_le]; omega⟩

/-- Away from both side edges and the top, Black must be on the bottom.
If the rook is already on the next rank, an additional file constraint
is necessary for White to win. -/
lemma edge_test {n k : ℕ} {w r b : ℤ × ℤ} {t : Bool}
    (win : MateIn n k ⟨w,r,b,t⟩)
    (sep : w.1 < b.1-1 ∨ b.1+1 < w.1 ∨ w.2 < b.2-1 ∨ b.2+1 < w.2)
    (hs : 0 ≤ r.2) (hy : 0 ≤ b.2)
    (left : (k : ℤ) + (if t then 0 else 1) < 2*b.1)
    (right : 2*b.1+k+(if t then 0 else 1) < 2*((n:ℤ)-1))
    (high : 2*b.2+k+(if t then 0 else 1) < 2*((n:ℤ)-1)) :
    b.2 = 0 ∧
      (t = true → r.2 = 1 → w.1 = b.1 ∨
        (w.1+r.1 = 2*b.1 ∧ (w.1 = b.1-1 ∨ w.1 = b.1+1))) ∧
      (t = false → w.2 = 2 ∧ r.2 ≠ 1 ∧
        (w.1 = b.1 ∨ ((w.1 = b.1-1 ∨ w.1 = b.1+1) ∧ r.1+w.1 = 2*b.1 ∧ 2 ≤ r.2))) := by
  induction k using Nat.strong_induction_on generalizing w r b t with
  | h k ih =>
    cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at left right high
    · have force : ∀ u, BMove n w r b u →
          u ≠ r ∧ ∃ j < k, MateIn n j ⟨w,r,u,true⟩ := by
        intro u hu
        rcases split_win win with m|⟨j,hj,e,_⟩|⟨j,hj,_,_,a⟩
        · exact (m.2.2 ⟨u,hu⟩).elim
        · cases e
        · exact ⟨(a u hu).1,j,hj,(a u hu).2⟩
      suffices tb : b.2 = 0 ∧ w.2 = 2 ∧ r.2 ≠ 1 ∧
        (w.1 = b.1 ∨ ((w.1 = b.1-1 ∨ w.1 = b.1+1) ∧ r.1+w.1 = 2*b.1 ∧ 2 ≤ r.2)) from
        ⟨tb.1, by simp, fun _ => tb.2⟩
      apply trap hy hs sep
      intro i j a c d e f g l m
      have mv : BMove n w r b (i,j) := by
        refine ⟨⟨by omega, by omega,f,by omega⟩,
          ⟨by simp only [ne_eq, Prod.ext_iff];omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩,
          by simp only [ne_eq, Prod.ext_iff];omega, ?_,?_⟩
        · rintro ⟨_,h1,h2⟩
          rw [abs_le] at h1 h2
          omega
        · rcases m with h|h
          · right
            intro att
            have ha := (lines att).2
            omega
          · left
            exact Prod.ext h.1.symm h.2.symm
      obtain ⟨ne,a',ha,ht⟩ := force (i,j) mv
      have H := ih a' ha ht l hs f (by simp only [if_true];omega) (by simp only [if_true];omega) (by simp only [if_true];omega)
      exact ⟨by simp only [ne_eq,Prod.ext_iff] at ne; omega, H.1, H.2.1 rfl⟩
    · rcases split_win win with m|⟨j,hj,_,a,c,H,wt⟩|⟨j,hj,e,_⟩
      · cases m.1
      · have g : c = r ∨ (a = w ∧ (r.1 = c.1 ∨ r.2 = c.2)) := by
          rcases H with h|⟨ha,_,_,_,mv⟩
          · exact Or.inl h.1
          · exact Or.inr ⟨ha, ((slide_box _ _ _).mp mv).2.1⟩
        have e : a.1 < b.1-1 ∨ b.1+1 < a.1 ∨ a.2 < b.2-1 ∨ b.2+1 < a.2 := by
          rcases H with ⟨_,_,_,_,ne,na⟩|⟨rfl,_⟩
          · exact clearance ne na
          · exact sep
        have hc : 0 ≤ c.2 := by
          rcases H with ⟨rfl,_⟩|⟨_,h,_⟩
          · exact hs
          · exact h.2.2.1
        have h := ih j hj wt e hc hy (by simp;omega) (by simp;omega) (by simp;omega)
        refine ⟨h.1,?_,by simp⟩
        intro _ hr
        have ha := h.2.2 rfl
        rcases g with rfl | ⟨rfl,q⟩
        · omega
        · omega
      · cases e


/- Run parallel to the bottom of the board. White's rook on the last
file cuts off the second rank. Approaching White's king lets it mate
in one. Moving the other way decreases the distance to the corner. -/

lemma wall_legal {n : ℕ} {a x : ℤ} (hn : 3 ≤ n)
    (ha : 0 ≤ a) (hp : a ≤ n) (hx : 0 ≤ x) (hd : x+2 ≤ n) (t : Bool) :
    Legal (n+1) ⟨(a,2),(n,1),(x,0),t⟩ := by
  have nc : ¬ Attacked (a,2) (n,1) (x,0) := by
    intro atck
    have h := (lines atck).2
    simp only at h
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ => nc⟩
  all_goals
    simp only [OnBoard, KAdj, ne_eq, Prod.ext_iff, abs_le]
    omega

lemma file_mate {n : ℕ} (hn : 3 ≤ n) (x : ℤ) (hx : 0 ≤ x) (hd : x+2 ≤ n) :
    HasDTM (n+1) 0 ⟨(x,2),(n,0),(x,0),false⟩ := by
  have atck : Attacked (x,2) (n,0) (x,0) :=
    zero_slides (by simp only [ne_eq,Prod.ext_iff];omega) rfl (by simp)
  refine ⟨?_, ?_, fun j _ => Nat.zero_le j⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;>
      simp only [OnBoard, KAdj, ne_eq, Prod.ext_iff, abs_le] <;> omega
  · change MateIn _ 0 _
    rw [MateIn]
    refine ⟨by simp,atck,?_⟩
    rintro ⟨⟨i,j⟩,on,adj,ne,ok,h⟩
    simp only [OnBoard, KAdj, ne_eq, Prod.ext_iff, abs_le] at on adj ne ok
    rcases h with e|no
    · simp only [Prod.ext_iff] at e
      omega
    · change ¬ Attacked (x,2) (n,0) (i,j) at no
      apply no
      apply zero_slides
      · simp only [ne_eq,Prod.ext_iff]
        omega
      · change (0:ℤ) = j; omega
      · change (2:ℤ) ≠ j; omega

lemma oppose {n : ℕ} (hn : 3 ≤ n) (x : ℤ) (hx : 0 ≤ x) (hd : x+2 ≤ n) :
    MateIn (n+1) 1 ⟨(x,2),(n,1),(x,0),true⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inl ⟨rfl,(x,2),(n,0),Or.inr ⟨rfl,?_,?_,?_,?_⟩,
    (file_mate hn x hx hd).2.1⟩)
  · simp only [OnBoard];omega
  · simp
  · simp only [ne_eq,Prod.ext_iff];omega
  · rw [slide_box]
    refine ⟨by simp, Or.inl rfl, ?_⟩
    rintro z (rfl|rfl) _ _ <;> simp only <;> omega

/-- Black is one file to the left of the attacking king. -/
lemma run_left {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j)
    (x : ℤ) (hx : 0 ≤ x) (hd : x+3 ≤ n)
    (retreat : 0 < x → MateIn (n+1) j ⟨(x+1,2),(n,1),(x-1,0),true⟩) :
    MateIn (n+1) (j+1) ⟨(x+1,2),(n,1),(x,0),false⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inr ⟨by simp,⟨(x+1,0),?_,by simp⟩,?_⟩)
  · refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp only [OnBoard];omega
    · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le];omega
    · simp
    · simp only [KAdj, ne_eq, Prod.ext_iff, abs_le];omega
    · intro atck
      have h := (lines atck).2
      simp only at h
      omega
  · rintro ⟨a,b⟩ ⟨on,adj,_,_,alt⟩
    simp only [OnBoard, KAdj, ne_eq, Prod.ext_iff, abs_le] at on adj
    refine ⟨by simp only [ne_eq,Prod.ext_iff];omega,?_⟩
    have hb : b = 0 := by
      rcases alt with e|h
      · simp only [Prod.ext_iff] at e
        omega
      by_contra bad
      change ¬ Attacked (x+1,2) (n,1) (a,b) at h
      apply h
      exact zero_slides (by simp only [ne_eq,Prod.ext_iff]; omega) (by show (1:ℤ) = b; omega) (by show (2:ℤ) ≠ b; omega)
    subst b
    rcases (show a = x-1 ∨ a = x+1 by omega) with rfl|rfl
    · exact retreat (by omega)
    · exact mono hj (oppose hn _ (by omega) (by omega))

lemma keep_up {n j : ℕ} (hn : 3 ≤ n) (x : ℤ) (hx : 0 ≤ x) (hd : x+3 ≤ n)
    (h : MateIn (n+1) j ⟨(x+1,2),(n,1),(x,0),false⟩) :
    MateIn (n+1) (j+1) ⟨(x+2,2),(n,1),(x,0),true⟩ := by
  rw [MateIn]
  refine Or.inr (Or.inl ⟨rfl,(x+1,2),(n,1),Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩,h⟩)
  all_goals
    simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le]
    omega


/- A discrete intermediate-value argument for remoteness. If layer k were
missing with the rook on the last file and the defending king on the left,
every step in the pursuit would keep the upper bound strictly below k.
But the file constraint of edge_test fails far enough along the edge. -/
lemma extra_file {n k : ℕ} (hn : k+4 ≤ n) :
    ∃ p : Pos, HasDTM (n+1) k p ∧ p.wr.1 = (n : ℤ) ∧ 2*p.bk.1 < (n : ℤ) := by
  have hn3 : 3 ≤ n := by omega
  rcases k with _|j
  · exact ⟨_, file_mate hn3 0 (by omega) (by omega),rfl,by simp; omega⟩
  by_contra none
  have drop : ∀ {p : Pos}, Legal (n+1) p → p.wr.1 = (n : ℤ) → 2*p.bk.1 < (n : ℤ) →
      MateIn (n+1) (j+1) p → MateIn (n+1) j p := by
    intro p leg hr hb win
    by_contra h
    refine none ⟨p, ⟨leg,win,?_⟩,hr,hb⟩
    intro i hi
    by_contra! e
    exact h (mono (by omega) hi)
  have hj : 1 ≤ j := by
    by_contra lt
    have h := drop (wall_legal hn3 (a:=0) (x:=0) (by omega) (by omega)
      (by omega) (by omega) true) rfl (by simp;omega)
      (mono (by omega) (oppose hn3 0 (by omega) (by omega)))
    obtain rfl : j = 0 := by omega
    simp [MateIn] at h
  have bounded : ∀ i : ℕ, i ≤ j/2+1 →
      MateIn (n+1) j ⟨((i:ℤ)+2,2),(n,1),(i,0),true⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro h
      have e : (i:ℤ)+3 ≤ n := by omega
      have slow : 0 < (i:ℤ) → MateIn (n+1) j ⟨((i:ℤ)+1,2),(n,1),((i:ℤ)-1,0),true⟩ := by
        intro hi
        have prev := ih (i-1) (by omega) (by omega)
        rw [show ((i-1 : ℕ):ℤ) = (i:ℤ)-1 by omega,
          show (i:ℤ)-1+2 = (i:ℤ)+1 by omega] at prev
        exact prev
      have ha := run_left hn3 hj i (by omega) e slow
      have hb := drop (wall_legal hn3 (a:=(i:ℤ)+1) (x:=i) (by omega) (by omega)
        (by omega) (by omega) false) rfl (by simp only;omega) ha
      exact drop (wall_legal hn3 (a:=(i:ℤ)+2) (x:=i) (by omega) (by omega)
        (by omega) (by omega) true) rfl (by simp only;omega) (keep_up hn3 i (by omega) e hb)
  have bad := bounded (j/2+1) le_rfl
  have hh := (edge_test bad (by simp only;omega) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp; omega)).2.1 rfl rfl
  simp only at hh
  omega


lemma mate_close {n : ℕ} (hn : 2 ≤ n) {w r b : ℤ × ℤ} (hb : OnBoard n b)
    (atck : Attacked w r b) (none : ¬ ∃ u, BMove n w r b u) :
    |w.1-b.1| ≤ 2 ∧ |w.2-b.2| ≤ 2 := by
  have nb : ∀ a : ℤ, 0 ≤ a → a < n →
      ∃ s : ℤ, 0 ≤ s ∧ s < n ∧ s ≠ a ∧ |a-s| ≤ 1 := by
    intro a h j
    by_cases e : a = 0
    · exact ⟨1,by omega,by omega,by omega,by rw [abs_le];omega⟩
    · exact ⟨a-1,by omega,by omega,by omega,by rw [abs_le];omega⟩
  obtain ⟨x,hx,hx',ne,h⟩ := nb _ hb.1 hb.2.1
  obtain ⟨y,hy,hy',nf,g⟩ := nb _ hb.2.2.1 hb.2.2.2
  have escape : ∃ u : ℤ × ℤ, OnBoard n u ∧ KAdj b u ∧ r.1 ≠ u.1 ∧ r.2 ≠ u.2 := by
    have ⟨nq,l⟩ := lines atck
    simp only [ne_eq,Prod.ext_iff] at nq
    rcases l with e|e
    · exact ⟨(x,b.2), ⟨hx,hx',hb.2.2⟩,
        ⟨by simp only [ne_eq,Prod.ext_iff];omega,h,by simp⟩,
        by simp only;omega,by simp only;omega⟩
    · exact ⟨(b.1,y), ⟨hb.1,hb.2.1,hy,hy'⟩,
        ⟨by simp only [ne_eq,Prod.ext_iff];omega,by simp,g⟩,
        by simp only;omega,by simp only;omega⟩
  obtain ⟨u,on,a,q,d⟩ := escape
  have ⟨_,e,f⟩ := a
  rw [abs_le] at e f
  by_contra bad
  simp only [abs_le] at bad
  refine none ⟨u,on,a,?_,?_,Or.inr ?_⟩
  · intro he
    subst u
    omega
  · rintro ⟨_,c,l⟩
    rw [abs_le] at c l
    omega
  · intro h
    exact (lines h).2.elim q d


/- A king more than two files or ranks away cannot help the rook
cover a two by two square at the defending king. Either a capture is
available or there is a reply in that square clear of both rook lines. -/
set_option maxHeartbeats 800000 in
lemma reply_box {n : ℕ} {w r b : ℤ × ℤ} {x y : ℤ}
    (hb : OnBoard n b)
    (far : ¬ (|w.1-b.1| ≤ 2 ∧ |w.2-b.2| ≤ 2))
    (xx : 0 ≤ x ∧ x < n ∧ x ≠ b.1 ∧ |b.1-x| ≤ 1)
    (yy : 0 ≤ y ∧ y < n ∧ y ≠ b.2 ∧ |b.2-y| ≤ 1) :
    ∃ u, BMove n w r b u ∧ (u.1=b.1 ∨ u.1=x) ∧ (u.2=b.2 ∨ u.2=y) := by
  have pick : ∃ i j : ℤ, (i=b.1 ∨ i=x) ∧ (j=b.2 ∨ j=y) ∧
      (i≠b.1 ∨ j≠b.2) ∧ ((i≠r.1 ∧ j≠r.2) ∨ (i=r.1 ∧ j=r.2)) := by
    by_cases a : x = r.1
    · by_cases c : y = r.2 ∨ b.2 = r.2
      · exact ⟨x,r.2,by omega,by omega,by omega,by omega⟩
      · exact ⟨b.1,y,by omega,by omega,by omega,by omega⟩
    · by_cases c : y = r.2
      · exact ⟨x,b.2,by omega,by omega,by omega,by omega⟩
      · exact ⟨x,y,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,j,ix,jy,ne,z⟩ := pick
  refine ⟨(i,j),?_,ix,jy⟩
  simp only [abs_le] at far xx yy
  unfold OnBoard at hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [OnBoard];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · simp only [ne_eq,Prod.ext_iff];omega
  · simp only [KAdj,ne_eq,Prod.ext_iff,abs_le];omega
  · rcases z with g|g
    · right
      intro atck
      have l := (lines atck).2
      simp only at l
      omega
    · exact Or.inl (Prod.ext g.1 g.2)

lemma away {n : ℕ} (hn : 2 ≤ n) (w a : ℤ) (l : 0 ≤ a) (h : a < n) :
    ∃ x : ℤ, (0 ≤ x ∧ x < n ∧ x ≠ a ∧ |a-x| ≤ 1) ∧
      ∀ u : ℤ, u=a ∨ u=x →
        (w ≤ a ∨ max 1 u ≤ max 1 a) ∧ (a ≤ w ∨ min a ((n:ℤ)-2) ≤ min u ((n:ℤ)-2)) := by
  by_cases e : a ≤ w
  · by_cases p : a = 0
    · refine ⟨1,by rw [abs_le];omega,?_⟩
      intro u hu
      omega
    · refine ⟨a-1,by rw [abs_le];omega,?_⟩
      intro u hu
      omega
  · by_cases p : a+1 = n
    · refine ⟨a-1,by rw [abs_le];omega,?_⟩
      intro u hu
      omega
    · refine ⟨a+1,by rw [abs_le];omega,?_⟩
      intro u hu
      omega

/- Count just White king moves. The one-square boundary allowance
accounts for the possibility of forcing Black off a board edge. -/
set_option maxHeartbeats 1200000 in
lemma pursuit {n k : ℕ} (hn : 2 ≤ n) {w r b : ℤ × ℤ} {t : Bool}
    (hb : OnBoard n b) (win : MateIn n k ⟨w,r,b,t⟩) :
    let c := (k:ℤ)+4+(if t then 1 else 0)
    2*(w.1-max 1 b.1) ≤ c ∧ 2*(min b.1 ((n:ℤ)-2)-w.1) ≤ c ∧
    2*(w.2-max 1 b.2) ≤ c ∧ 2*(min b.2 ((n:ℤ)-2)-w.2) ≤ c := by
  induction k using Nat.strong_induction_on generalizing w r b t with
  | h k ih =>
    dsimp only
    by_cases near : |w.1-b.1| ≤ 2 ∧ |w.2-b.2| ≤ 2
    · simp only [abs_le] at near
      split <;> omega
    rcases split_win win with ⟨_,a,z⟩ | ⟨j,e,rfl,u,v,m,h⟩ | ⟨j,e,rfl,_,all⟩
    · exact (near (mate_close hn hb a z)).elim
    · have hh := ih j e hb h
      simp only [Bool.false_eq_true, if_true, if_false] at hh ⊢
      rcases m with ⟨_,_,⟨_,l,q⟩,_⟩|⟨rfl,_⟩
      · simp only [abs_le] at l q
        omega
      · omega
    · obtain ⟨x,g,hx⟩ := away hn w.1 b.1 hb.1 hb.2.1
      obtain ⟨y,d,hy⟩ := away hn w.2 b.2 hb.2.2.1 hb.2.2.2
      obtain ⟨u,m,ix,jy⟩ := reply_box (r:=r) hb near g d
      have hh := ih j e m.1 (all u m).2
      simp only [Bool.false_eq_true, if_true, if_false] at hh ⊢
      have l := hx _ ix
      have q := hy _ jy
      omega


/- The two outermost cells at one end of a coordinate become a strip
of three cells on the longer board. Until a king reaches it, a rook
may use any cell in that strip. A move inside the strip must still
change coordinate. We have two choices even on the shorter board. -/
lemma axis_step {n : ℕ} (hn : 4 ≤ n) {d : ℤ} (hd : d = 0 ∨ d = 1)
    {E : ℤ → ℤ → Prop}
    (spec : ∀ u v, E u v ↔ v = u + d ∨
      (d = 0 ∧ (n:ℤ)-2 ≤ u ∧ (n:ℤ)-2 ≤ v) ∨ (d = 1 ∧ u ≤ 1 ∧ v ≤ 2))
    {r R : ℤ} (hr : 0 ≤ r ∧ r < (n:ℤ)) (hR : 0 ≤ R ∧ R ≤ (n:ℤ))
    (hrR : E r R) :
    (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S ≤ (n:ℤ) ∧ E s S ∧ (r=s ↔ R=S)) ∧
    (∀ S, 0 ≤ S → S ≤ (n:ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ E s S ∧ (r=s ↔ R=S)) := by
  have h := (spec r R).mp hrR
  constructor
  · intro s l u
    by_cases e : r = s
    · subst s
      exact ⟨R,hR.1,hR.2,hrR,by simp⟩
    by_cases q : R = s + d
    · refine ⟨r+d,by omega,by omega,(spec _ _).mpr ?_,by omega⟩
      omega
    · exact ⟨s+d,by omega,by omega,(spec _ _).mpr (Or.inl rfl),by omega⟩
  · intro S l u
    by_cases e : R = S
    · subst S
      exact ⟨r,hr.1,hr.2,hrR,by simp⟩
    by_cases a : d = 0 ∧ (n:ℤ)-2 ≤ S
    · refine ⟨if r = n-1 then (n:ℤ)-2 else (n:ℤ)-1,?_⟩
      split <;> rw [spec] <;> omega
    by_cases b : d = 1 ∧ S ≤ 2
    · refine ⟨if r = 0 then 1 else 0,?_⟩
      split <;> rw [spec] <;> omega
    refine ⟨S-d,by omega,by omega,(spec _ _).mpr (Or.inl (by omega)),?_⟩
    omega

/-- The relation preserves comparisons with any coordinate on the inner
side of the strip. -/
lemma axis_order {n : ℕ} {d : ℤ} {E : ℤ → ℤ → Prop}
    (spec : ∀ u v, E u v ↔ v = u + d ∨
      (d = 0 ∧ (n:ℤ)-2 ≤ u ∧ (n:ℤ)-2 ≤ v) ∨ (d = 1 ∧ u ≤ 1 ∧ v ≤ 2))
    {x : ℤ} (inside : (d = 0 ∧ x+2 < (n:ℤ)) ∨ (d = 1 ∧ 2 ≤ x))
    {r R : ℤ} (rr : E r R) :
    (x = r ↔ x+d = R) ∧ (x < r ↔ x+d < R) ∧ (r < x ↔ R < x+d) := by
  rw [spec] at rr
  omega

/- The two endpoint coordinates may each sit anywhere in a distant
strip. Whether each coordinate changes is specified independently. -/
lemma corresponding_slide
    {F : ℤ × ℤ → ℤ × ℤ} {X Y : ℤ → ℤ → Prop} {f g : ℤ × ℤ → Prop}
    {r s R S : ℤ × ℤ} (rx : X r.1 R.1) (ry : Y r.2 R.2)
    (sx : X s.1 S.1) (sy : Y s.2 S.2)
    (ex : r.1=s.1 ↔ R.1=S.1) (ey : r.2=s.2 ↔ R.2=S.2)
    (image : ∀ z, f z → g (F z)) (onto : ∀ Z, g Z → ∃ z, f z ∧ F z = Z)
    (see : ∀ z, f z → ∀ a A : ℤ × ℤ, X a.1 A.1 → Y a.2 A.2 →
      (z.1=a.1 ↔ (F z).1=A.1) ∧ (z.2=a.2 ↔ (F z).2=A.2) ∧
      (z.1<a.1 ↔ (F z).1<A.1) ∧ (a.1<z.1 ↔ A.1<(F z).1) ∧
      (z.2<a.2 ↔ (F z).2<A.2) ∧ (a.2<z.2 ↔ A.2<(F z).2)) :
    Slide f r s ↔ Slide g R S := by
  rw [slide_box, slide_box]
  simp only [ne_eq,Prod.ext_iff,ex,ey]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h Z hZ
    obtain ⟨z,hz,rfl⟩ := onto Z hZ
    obtain ⟨a,b,c,d,e,i⟩ := see z hz r R rx ry
    obtain ⟨u,v,w,x,y,j⟩ := see z hz s S sx sy
    simpa only [a,b,c,d,e,i,u,v,w,x,y,j] using h z hz
  · intro h z hz
    obtain ⟨a,b,c,d,e,i⟩ := see z hz r R rx ry
    obtain ⟨u,v,w,x,y,j⟩ := see z hz s S sx sy
    simp only [a,b,c,d,e,i,u,v,w,x,y,j]
    exact h _ (image z hz)


/-- One direction of a bounded comparison of the two game trees.
Every Black reply must be accounted for, even in the checkmate case. -/
lemma replay {n m k : ℕ} {w r b W R B : ℤ × ℤ} {t : Bool}
    (attack : Attacked w r b → Attacked W R B)
    (front : t = false → ∀ u, BMove n w r b u → ∃ U, BMove m W R B U ∧ (u=r ↔ U=R))
    (back : t = false → ∀ U, BMove m W R B U → ∃ u, BMove n w r b u ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ → MateIn m j ⟨W,R,U,true⟩)
    (white : ∀ a c, WMove n w r b a c → ∃ A C, WMove m W R B A C ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ → MateIn m j ⟨A,C,B,false⟩)
    (h : MateIn n k ⟨w,r,b,t⟩) : MateIn m k ⟨W,R,B,t⟩ := by
  rcases split_win h with ⟨rfl,a,z⟩ | ⟨j,e,rfl,u,v,mv,g⟩ | ⟨j,e,rfl,⟨u,mv,no⟩,all⟩
  · apply mono (Nat.zero_le k)
    rw [MateIn]
    refine ⟨by simp,attack a,?_⟩
    rintro ⟨U,hU⟩
    obtain ⟨u,hu,_⟩ := back rfl U hU
    exact z ⟨u,hu⟩
  · obtain ⟨A,C,hAC,q⟩ := white u v mv
    apply mono (Nat.succ_le_iff.mpr e)
    rw [MateIn]
    exact Or.inr (Or.inl ⟨rfl,A,C,hAC,q j e g⟩)
  · obtain ⟨V,hV,q⟩ := front rfl u mv
    apply mono (Nat.succ_le_iff.mpr e)
    rw [MateIn]
    refine Or.inr (Or.inr ⟨by simp,⟨V,hV,mt q.mpr no⟩,?_⟩)
    intro U hU
    obtain ⟨v,hv,d,a⟩ := back rfl U hU
    exact ⟨mt d.mpr (all v hv).1,a j e (all v hv).2⟩

/-- Back and forth for both colours at every strictly shorter horizon. -/
lemma replay_iff {n m k : ℕ} {w r b W R B : ℤ × ℤ} {t : Bool}
    (attack : Attacked w r b ↔ Attacked W R B)
    (front : t = false → ∀ u, BMove n w r b u → ∃ U, BMove m W R B U ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ ↔ MateIn m j ⟨W,R,U,true⟩)
    (back : t = false → ∀ U, BMove m W R B U → ∃ u, BMove n w r b u ∧ (u=r ↔ U=R) ∧
       ∀ j < k, MateIn n j ⟨w,r,u,true⟩ ↔ MateIn m j ⟨W,R,U,true⟩)
    (white : ∀ a c, WMove n w r b a c → ∃ A C, WMove m W R B A C ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ ↔ MateIn m j ⟨A,C,B,false⟩)
    (rev : ∀ A C, WMove m W R B A C → ∃ a c, WMove n w r b a c ∧
       ∀ j < k, MateIn n j ⟨a,c,b,false⟩ ↔ MateIn m j ⟨A,C,B,false⟩) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn m k ⟨W,R,B,t⟩ := by
  constructor
  · apply replay attack.mp
    · intro ht u h
      obtain ⟨U,H,e,_⟩ := front ht u h
      exact ⟨U,H,e⟩
    · intro ht U H
      obtain ⟨u,h,e,f⟩ := back ht U H
      exact ⟨u,h,e,fun j hj => (f j hj).mp⟩
    · intro a c h
      obtain ⟨A,C,H,f⟩ := white a c h
      exact ⟨A,C,H,fun j hj => (f j hj).mp⟩
  · apply replay attack.mpr
    · intro ht U H
      obtain ⟨u,h,e,_⟩ := back ht U H
      exact ⟨u,h,e.symm⟩
    · intro ht u h
      obtain ⟨U,H,e,f⟩ := front ht u h
      exact ⟨U,H,e.symm,fun j hj => (f j hj).mpr⟩
    · intro A C H
      obtain ⟨a,c,h,f⟩ := rev A C H
      exact ⟨a,c,h,fun j hj => (f j hj).mpr⟩


/- The two endpoints of a rook move need not have the same order in a
distant strip. Comparing them both to the kings and preserving coordinate
equalities suffices. This lemma separates the game from the geometry. -/
set_option maxHeartbeats 2000000 in
lemma compare_game {n m : ℕ}
    (F : ℤ × ℤ → ℤ × ℤ) (onto : Function.Surjective F)
    (fx : ∀ a b, F a = F b ↔ a = b)
    (adj : ∀ a b, KAdj (F a) (F b) ↔ KAdj a b)
    (inside : ∀ a, OnBoard n a → OnBoard m (F a))
    (X Y : ℤ → ℤ → Prop)
    (keep : ∀ z, X z.1 (F z).1 ∧ Y z.2 (F z).2)
    (xstep : ∀ r R, 0 ≤ r → r < (n:ℤ) → 0 ≤ R → R < (m:ℤ) → X r R →
      (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < (m:ℤ) ∧ X s S ∧ (r=s ↔ R=S)) ∧
      (∀ S, 0 ≤ S → S < (m:ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ X s S ∧ (r=s ↔ R=S)))
    (ystep : ∀ r R, 0 ≤ r → r < (n:ℤ) → 0 ≤ R → R < (m:ℤ) → Y r R →
      (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < (m:ℤ) ∧ Y s S ∧ (r=s ↔ R=S)) ∧
      (∀ S, 0 ≤ S → S < (m:ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧ Y s S ∧ (r=s ↔ R=S)))
    (Core : ℤ × ℤ → Prop) (Far : ℕ → ℤ × ℤ → Prop)
    (core_board : ∀ u, Core u → (OnBoard n u ↔ OnBoard m (F u)))
    (view : ∀ z, Core z → ∀ a A : ℤ × ℤ, X a.1 A.1 → Y a.2 A.2 →
      (z.1=a.1 ↔ (F z).1=A.1) ∧ (z.2=a.2 ↔ (F z).2=A.2) ∧
      (z.1<a.1 ↔ (F z).1<A.1) ∧ (a.1<z.1 ↔ A.1<(F z).1) ∧
      (z.2<a.2 ↔ (F z).2<A.2) ∧ (a.2<z.2 ↔ A.2<(F z).2))
    (close : ∀ i b w r R (t : Bool), OnBoard n b → Far (i+if t then 0 else 1) b →
      (MateIn n i ⟨w,r,b,t⟩ ∨ MateIn m i ⟨F w,R,F b,t⟩) →
      (Core w ∧ ∀ u, KAdj w u → Core u) ∧ (Core b ∧ ∀ u, KAdj b u → Core u))
    (decr : ∀ i b, Far i b → (∀ j ≤ i, Far j b) ∧
      ∀ j, j+2 ≤ i → ∀ u, KAdj b u → Far j u)
    (k : ℕ) (w r b R : ℤ × ℤ) (t : Bool)
    (hb : OnBoard n b) (hr : OnBoard n r) (hr' : OnBoard m R)
    (rx : X r.1 R.1) (ry : Y r.2 R.2) (room : Far (k+if t then 0 else 1) b) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn m k ⟨F w,R,F b,t⟩ := by
  induction k using Nat.strong_induction_on generalizing w r b R t with
  | h k ih =>
    by_cases e : MateIn n k ⟨w,r,b,t⟩ ∨ MateIn m k ⟨F w,R,F b,t⟩
    case neg => exact iff_of_false (fun h => e (.inl h)) (fun h => e (.inr h))
    have ⟨⟨cw,aw⟩,⟨cb,ab⟩⟩ := close _ _ _ _ _ _ hb room e
    have white_step : ∀ j < k, Far (j+if false then 0 else 1) b :=
      fun j hj => (decr _ _ room).1 _ (by cases t <;> simp <;> omega)
    have black_step : t = false → ∀ j < k, ∀ u, KAdj b u → Far (j+if true then 0 else 1) u :=
      fun ht j hj => (decr _ _ room).2 _ (by subst t; simp; omega)
    have equal : ∀ u, Core u → (u = r ↔ F u = R) := by
      intro u h
      have g := view u h r R rx ry
      rw [Prod.ext_iff,Prod.ext_iff]
      exact and_congr g.1 g.2.1
    have hit : ∀ u, Core u → (Attacked w r u ↔ Attacked (F w) R (F u)) := by
      intro u h
      have q := view u h r R rx ry
      refine corresponding_slide (F:=F) rx ry (keep u).1 (keep u).2
        (by simpa only [eq_comm] using q.1) (by simpa only [eq_comm] using q.2.1)
        ?_ ?_ ?_
      · rintro _ rfl
        rfl
      · rintro _ rfl
        exact ⟨w,rfl,rfl⟩
      · rintro _ rfl
        exact view _ cw
    have black : ∀ u, KAdj b u → (BMove n w r b u ↔ BMove m (F w) R (F b) (F u)) := by
      intro u ha
      have h := ab u ha
      simp only [BMove, adj, ne_eq, fx, core_board u h, equal u h, hit u h]
    have rook : ∀ s S : ℤ × ℤ, X s.1 S.1 → Y s.2 S.2 →
        (r.1=s.1 ↔ R.1=S.1) → (r.2=s.2 ↔ R.2=S.2) →
        (s ≠ w ∧ s ≠ b ∧ Slide (fun z => z=w ∨ z=b) r s ↔
          S ≠ F w ∧ S ≠ F b ∧ Slide (fun z => z=F w ∨ z=F b) R S) := by
      intro s S sx sy ex ey
      have same : ∀ u, Core u → (s=u ↔ S=F u) := by
        intro u hu
        have g := view u hu s S sx sy
        rw [eq_comm,eq_comm (a:=S),Prod.ext_iff,Prod.ext_iff]
        exact and_congr g.1 g.2.1
      rw [ne_eq,ne_eq,ne_eq,ne_eq,same w cw,same b cb]
      refine and_congr_right fun _ => and_congr_right fun _ =>
        corresponding_slide (F:=F) rx ry sx sy ex ey ?_ ?_ ?_
      · rintro z (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro z (rfl|rfl)
        · exact ⟨w,Or.inl rfl,rfl⟩
        · exact ⟨b,Or.inr rfl,rfl⟩
      · rintro z (rfl|rfl)
        · exact view _ cw
        · exact view _ cb
    have xs := xstep _ _ hr.1 hr.2.1 hr'.1 hr'.2.1 rx
    have ys := ystep _ _ hr.2.2.1 hr.2.2.2 hr'.2.2.1 hr'.2.2.2 ry
    apply replay_iff (hit b cb)
    · intro ht u hu
      have au := hu.2.1
      exact ⟨F u,(black u au).mp hu,equal u (ab u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (black_step ht j hj u au)⟩
    · intro ht U h
      obtain ⟨u,rfl⟩ := onto U
      have au := (adj b u).mp h.2.1
      have hu := (black u au).mpr h
      exact ⟨u,hu,equal u (ab u au),fun j hj =>
        ih j hj w r u R true hu.1 hr hr' rx ry (black_step ht j hj u au)⟩
    · rintro a c (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩)
      · refine ⟨F a,R,Or.inl ⟨rfl,inside _ h,(adj _ _).mpr au,mt (equal a (aw a au)).mpr e,
          mt (fx _ _).mp g,mt (adj _ _).mp q⟩,fun j hj =>
          ih j hj a _ _ R false hb hr hr' rx ry (white_step j hj)⟩
      · obtain ⟨u,l,p,x,e⟩ := xs.1 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.1 _ h.2.2.1 h.2.2.2
        have on : OnBoard m (u,v) := ⟨l,p,g,q⟩
        exact ⟨F a,(u,v),Or.inr ⟨rfl,on,(rook c (u,v) x y e d).mp mv⟩,
          fun j hj => ih j hj a c b (u,v) false hb h on x y (white_step j hj)⟩
    · rintro A C (⟨rfl,h,au,e,g,q⟩|⟨rfl,h,mv⟩)
      · obtain ⟨a,rfl⟩ := onto A
        have u := (adj _ _).mp au
        have a' := aw _ u
        exact ⟨a,r,Or.inl ⟨rfl,(core_board a a').mpr h,u,mt (equal a a').mp e,
          mt (fx _ _).mpr g,mt (adj _ _).mpr q⟩,
          fun j hj => ih j hj a r b C false hb hr hr' rx ry (white_step j hj)⟩
      · obtain ⟨u,l,p,x,e⟩ := xs.2 _ h.1 h.2.1
        obtain ⟨v,g,q,y,d⟩ := ys.2 _ h.2.2.1 h.2.2.2
        have on : OnBoard n (u,v) := ⟨l,p,g,q⟩
        exact ⟨w,(u,v),Or.inr ⟨rfl,on,(rook (u,v) C x y e d).mpr mv⟩,
          fun j hj => ih j hj w (u,v) b C false hb on h x y (white_step j hj)⟩


/- Translate the old board by d inside the larger board. Add each new
boundary sufficiently far from the defender. -/
set_option maxHeartbeats 2400000 in
lemma shift_mate {n k : ℕ} (hn : 4 ≤ n)
    {d w r b : ℤ × ℤ} {t : Bool}
    (hb : OnBoard n b) (hr : OnBoard n r)
    (hx : (d.1=0 ∧ 2*max 1 b.1+k+13 ≤ 2*(n:ℤ)) ∨
      (d.1=1 ∧ (k:ℤ)+11 ≤ 2*min b.1 ((n:ℤ)-2)))
    (hy : (d.2=0 ∧ 2*max 1 b.2+k+13 ≤ 2*(n:ℤ)) ∨
      (d.2=1 ∧ (k:ℤ)+11 ≤ 2*min b.2 ((n:ℤ)-2))) :
    MateIn n k ⟨w,r,b,t⟩ ↔ MateIn (n+1) k
      ⟨(w.1+d.1,w.2+d.2),(r.1+d.1,r.2+d.2),(b.1+d.1,b.2+d.2),t⟩ := by
  let F := fun z : ℤ × ℤ => (z.1+d.1,z.2+d.2)
  let E := fun a u v : ℤ => v = u + a ∨
      (a = 0 ∧ (n:ℤ)-2 ≤ u ∧ (n:ℤ)-2 ≤ v) ∨ (a = 1 ∧ u ≤ 1 ∧ v ≤ 2)
  let inner := fun a x : ℤ => (a=0 ∧ x+2 < (n:ℤ)) ∨ (a=1 ∧ 2 ≤ x)
  let Core := fun z : ℤ × ℤ => inner d.1 z.1 ∧ inner d.2 z.2
  let margin := fun (i : ℕ) (a x : ℤ) =>
    (a=0 ∧ 2*max 1 x+i+12 ≤ 2*(n:ℤ)) ∨ (a=1 ∧ (i:ℤ)+10 ≤ 2*min x ((n:ℤ)-2))
  let Far := fun (i : ℕ) (z : ℤ × ℤ) => margin i d.1 z.1 ∧ margin i d.2 z.2
  have ax : d.1 = 0 ∨ d.1 = 1 := by omega
  have ay : d.2 = 0 ∨ d.2 = 1 := by omega
  have emb : ∀ z, OnBoard n z → OnBoard (n+1) (F z) := by
    intro z hz
    simp only [OnBoard,F] at hz ⊢
    omega
  have translate : ∀ z, E d.1 z.1 (F z).1 ∧ E d.2 z.2 (F z).2 :=
    fun _ => ⟨Or.inl rfl,Or.inl rfl⟩
  have mov : ∀ a, a=0 ∨ a=1 → ∀ u v, 0 ≤ u → u < (n:ℤ) → 0 ≤ v →
      v < ((n+1:ℕ):ℤ) → E a u v →
      (∀ s, 0 ≤ s → s < (n:ℤ) → ∃ S, 0 ≤ S ∧ S < ((n+1:ℕ):ℤ) ∧
        E a s S ∧ (u=s ↔ v=S)) ∧
      (∀ S, 0 ≤ S → S < ((n+1:ℕ):ℤ) → ∃ s, 0 ≤ s ∧ s < (n:ℤ) ∧
        E a s S ∧ (u=s ↔ v=S)) := by
    intro a ha u v l h l' h' rr
    have step := axis_step hn ha (E:=E a) (fun _ _ => Iff.rfl) ⟨l,h⟩ ⟨l',by omega⟩ rr
    constructor
    · intro s p q
      obtain ⟨S,i,j,hS⟩ := step.1 s p q
      exact ⟨S,i,by omega,hS⟩
    · intro S p q
      exact step.2 S p (by omega)
  refine compare_game (n:=n) (m:=n+1) F ?_ ?_ ?_ emb
    (E d.1) (E d.2) translate (mov _ ax) (mov _ ay) Core Far ?_ ?_ ?_ ?_
    k w r b (F r) t hb hr (emb r hr) (translate r).1 (translate r).2 ?_
  · intro z
    exact ⟨(z.1-d.1,z.2-d.2), by simp [F]⟩
  · intro a b
    simp [F,Prod.ext_iff]
  · intro a b
    simp [KAdj,F,Prod.ext_iff]
  · intro u c
    simp only [OnBoard,F,Core,inner] at c ⊢
    omega
  · intro z h a A x y
    obtain ⟨e,i,j⟩ := axis_order (n:=n) (d:=d.1) (E:=E d.1) (fun _ _ => Iff.rfl) h.1 x
    obtain ⟨q,l,s⟩ := axis_order (n:=n) (d:=d.2) (E:=E d.2) (fun _ _ => Iff.rfl) h.2 y
    exact ⟨e,q,i,j,l,s⟩
  · intro i u a c C turn on g win
    have tight : 2*(a.1-max 1 u.1) ≤ (i:ℤ)+5 ∧
        2*(min u.1 ((n:ℤ)-2)-a.1) ≤ (i:ℤ)+5 ∧
        2*(a.2-max 1 u.2) ≤ (i:ℤ)+5 ∧ 2*(min u.2 ((n:ℤ)-2)-a.2) ≤ (i:ℤ)+5 := by
      rcases win with h|h
      · have p := pursuit (by omega) on h
        dsimp only at p
        split at p <;> omega
      · have p := pursuit (by omega) (emb u on) h
        dsimp only [F] at p
        split at p <;> omega
    have clear : ∀ z : ℤ × ℤ,
        2*(z.1-max 1 u.1) ≤ (i:ℤ)+7 → 2*(min u.1 ((n:ℤ)-2)-z.1) ≤ (i:ℤ)+7 →
        2*(z.2-max 1 u.2) ≤ (i:ℤ)+7 → 2*(min u.2 ((n:ℤ)-2)-z.2) ≤ (i:ℤ)+7 → Core z := by
      intro z h j l q
      simp only [Far,margin] at g
      simp only [Core,inner]
      omega
    refine ⟨⟨clear a (by omega) (by omega) (by omega) (by omega),?_⟩,
      clear u (by omega) (by omega) (by omega) (by omega),?_⟩
    · rintro z ⟨_,p,q⟩
      simp only [abs_le] at p q
      exact clear z (by omega) (by omega) (by omega) (by omega)
    · rintro z ⟨_,p,q⟩
      simp only [abs_le] at p q
      exact clear z (by omega) (by omega) (by omega) (by omega)
  · intro i u g
    simp only [Far,margin] at g ⊢
    constructor
    · intro j h
      omega
    · rintro j h z ⟨_,p,o⟩
      simp only [abs_le] at p o
      omega
  · simp only [Far,margin]
    split <;> omega


/- We use the distant-side choice of @chaselario for the older one-ply
problem. Only the geometric idea and finite-orbit argument are needed.
We recover the entire orbit by mapping each image back separately, so
the choice in a central tie need not commute with reflection. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/proofs/oeis-a358339.R1.H1.lean#L114-L119 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/reductions/oeis-a358339.R1.lean#L1539-L1546 (via LTS Wiki)

lemma finite_orbits (n k : ℕ) :
    {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p}.Finite := by
  have f : {s : ℤ × ℤ | OnBoard n s}.Finite := by
    apply Set.Finite.subset ((Set.finite_Icc (0:ℤ) (n:ℤ)).prod (Set.finite_Icc (0:ℤ) (n:ℤ)))
    intro s h
    exact ⟨⟨h.1,h.2.1.le⟩,⟨h.2.2.1,h.2.2.2.le⟩⟩
  have fin : {p : Pos | HasDTM n k p}.Finite := by
    refine Set.Finite.of_injOn (f := fun p : Pos => (p.wk,p.wr,p.bk,p.wtm))
      (t := {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ {s | OnBoard n s} ×ˢ
        (Set.univ : Set Bool)) ?_ ?_ (f.prod (f.prod (f.prod Set.finite_univ)))
    · intro p hp
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,Set.mem_univ _⟩
    · rintro ⟨a,b,c,d⟩ _ ⟨u,v,w,t⟩ _ h
      exact Pos.mk.injEq _ _ _ _ _ _ _ _ |>.mpr (by simpa using h)
  apply (fin.image (orbit n)).subset
  rintro o ⟨p,hp,rfl⟩
  exact ⟨p,hp,rfl⟩

lemma safe_legality {n k : ℕ} (hn : 4 ≤ n) {d w r b : ℤ × ℤ} {t : Bool}
    (h : HasDTM n k ⟨w,r,b,t⟩)
    (hx : (d.1=0 ∧ 2*max 1 b.1+k+13 ≤ 2*(n:ℤ)) ∨
      (d.1=1 ∧ (k:ℤ)+11 ≤ 2*min b.1 ((n:ℤ)-2)))
    (hy : (d.2=0 ∧ 2*max 1 b.2+k+13 ≤ 2*(n:ℤ)) ∨
      (d.2=1 ∧ (k:ℤ)+11 ≤ 2*min b.2 ((n:ℤ)-2))) :
    HasDTM (n+1) k ⟨(w.1+d.1,w.2+d.2),(r.1+d.1,r.2+d.2),(b.1+d.1,b.2+d.2),t⟩ := by
  obtain ⟨⟨hw,hr,hb,ne1,ne2,ne3,na,nt⟩,win,least⟩ := h
  have htrans : ∀ j ≤ k, MateIn n j ⟨w,r,b,t⟩ ↔ MateIn (n+1) j
      ⟨(w.1+d.1,w.2+d.2),(r.1+d.1,r.2+d.2),(b.1+d.1,b.2+d.2),t⟩ :=
    fun j hj => shift_mate hn hb hr (by omega) (by omega)
  refine ⟨?_,(htrans k le_rfl).mp win,?_⟩
  · have emb : ∀ z : ℤ × ℤ, OnBoard n z → OnBoard (n+1) (z.1+d.1,z.2+d.2) := by
      intro z on
      simp only [OnBoard] at on ⊢
      omega
    refine ⟨emb _ hw,emb _ hr,emb _ hb,?_,?_,?_,?_,?_⟩
    · simpa [Prod.ext_iff] using ne1
    · simpa [Prod.ext_iff] using ne2
    · simpa [Prod.ext_iff] using ne3
    · simpa [KAdj,Prod.ext_iff] using na
    · intro hq h'
      apply nt hq
      simp only [Attacked,slide_box,ne_eq,Prod.ext_iff] at h' ⊢
      simpa using h'
  · intro j hj
    by_contra! bad
    exact (Nat.not_le_of_gt bad) (least ((htrans j bad.le).mpr hj))

/- All positions of exact DTM k can be carried to the (n+1)-board.
The new far-file orbit cannot occur among the images. Consequently
the count increases even without assuming that the larger layer is
nonempty. -/
set_option maxHeartbeats 3000000 in
theorem wide {n k : ℕ} (hn : k+12 ≤ n) : A n k < A (n+1) k := by
  classical
  let d := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let u := fun a : ℤ => if 2*a < n then (0:ℤ) else 1
  let place := fun (b z : ℤ × ℤ) => (z.1+d b.1,z.2+d b.2)
  let undo := fun (b z : ℤ × ℤ) => (z.1-u b.1,z.2-u b.2)
  let up := fun p : Pos =>
    Pos.mk (place p.bk p.wk) (place p.bk p.wr) (place p.bk p.bk) p.wtm
  let down := fun p : Pos =>
    Pos.mk (undo p.bk p.wk) (undo p.bk p.wr) (undo p.bk p.bk) p.wtm
  have stay (a x : ℤ) : x+d a-u (a+d a) = x := by
    simp only [u,d]
    split_ifs <;> omega
  have flip (a x : ℤ) : (n:ℤ)-(x+d a)-u ((n:ℤ)-(a+d a)) = (n:ℤ)-1-x := by
    simp only [u,d]
    split_ifs <;> omega
  have point (i : Fin 8) (b z : ℤ × ℤ) :
      undo (d4Apply (n+1) i (place b b)) (d4Apply (n+1) i (place b z)) = d4Apply n i z := by
    fin_cases i <;> simp [d4Apply,place,undo,stay,flip]
  have invert (p : Pos) (i : Fin 8) : down (mapPos (n+1) i (up p)) = mapPos n i p := by
    simp only [down,up,mapPos,point]
  have decode (p : Pos) : down '' orbit (n+1) (up p) = orbit n p := by
    ext q
    constructor
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(invert _ _).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,invert _ _⟩
  have retain : ∀ p, HasDTM n k p → HasDTM (n+1) k (up p) := by
    rintro ⟨w,r,b,t⟩ h
    exact safe_legality (d:=(d b.1,d b.2)) (by omega) h
      (by simp only [d];split <;> omega) (by simp only [d];split <;> omega)
  obtain ⟨p,hp,hw,hb⟩ := extra_file (k:=k) (n:=n) (by omega)
  have miss : ∀ q, Legal n q → p ∉ orbit (n+1) (up q) := by
    rintro q h ⟨i,eq⟩
    have on := h.2.1
    unfold OnBoard at on
    have e := (congrArg (fun s : Pos => s.wr.1) eq).trans hw
    have j : 2*(mapPos (n+1) i (up q)).bk.1 < (n:ℤ) := by rwa [eq]
    fin_cases i <;> simp [mapPos,d4Apply,up,place,d] at e j <;> split_ifs at * <;> omega
  let W := fun m => {o : Set Pos | ∃ q, HasDTM m k q ∧ o = orbit m q}
  let _ : Nonempty Pos := ⟨p⟩
  have reps : ∀ o ∈ W n, ∃ q, HasDTM n k q ∧ o = orbit n q := fun _ h => h
  choose! rep hrep heq using reps
  let f := fun o => orbit (n+1) (up (rep o))
  have inj : Set.InjOn f (W n) := by
    intro a ha b h e
    have g := congrArg (fun s => down '' s) e
    dsimp only [f] at g
    rw [decode,decode] at g
    exact (heq a ha).trans (g.trans (heq b h).symm)
  have strict : f '' W n ⊂ W (n+1) := by
    constructor
    · rintro _ ⟨o,h,rfl⟩
      exact ⟨_,retain _ (hrep o h),rfl⟩
    · intro cover
      obtain ⟨o,h,e⟩ := cover (show orbit (n+1) p ∈ W (n+1) from ⟨p,hp,rfl⟩)
      apply miss (rep o) (hrep o h).1
      change p ∈ f o
      rw [e]
      exact ⟨0,rfl⟩
  change (W n).ncard < (W (n+1)).ncard
  rw [← inj.ncard_image]
  exact Set.ncard_lt_ncard strict (finite_orbits _ _)

end RookStrip

/-- The twelve diagonals through the layer k = n and on its short-game side. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → k ≤ n → n < k+12 → A (n+1) k ≠ 0 → A n k < A (n+1) k

/-- Longer games, including layers near the maximum distance to mate. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → n < k → A (n+1) k ≠ 0 → A n k < A (n+1) k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358339_c2.main := by
  intro short long n k hn occupied
  by_cases wide : k+12 ≤ n
  · exact RookStrip.wide wide
  rcases le_or_gt k n with e|e
  · exact short n k hn e (by omega) occupied
  · exact long n k hn e occupied

end OMA.R_oeis_a358339_c2_R2
