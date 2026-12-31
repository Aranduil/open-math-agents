import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
/- The normalized Delacorte formula follows @thehalvo and @sbkoth; Pavlovsky reported the value for the 8 by 8 board. The genuine original grid bounds below use the displayed integral physical salaries. -/
section
/- Original physical grid bound. Four-corner normalization follows @thehalvo and @sbkoth; Pavlovsky reported the value 137617. -/
namespace OriginalChairOwnersAndMenus
def s0 : Array ℕ := #[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]
def s1 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]
def s2 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s3 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]
def s4 : Array ℕ := #[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]
def s5 : Array ℕ := #[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]
def s6 : Array ℕ := #[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]
def s8 : Array ℕ := #[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
def s9 : Array ℕ := #[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]
def s12 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]
def s13 : Array ℕ := #[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]
def s15 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s17 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s18 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s20 : Array ℕ := #[5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5]
def s24 : Array ℕ := #[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s31 : Array ℕ := #[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]
def s34 : Array (Fin 64) := #[10,21,32,43,54]
def s46 : Array ℕ := #[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s49 : Array (Fin 64) := #[12,25,38,51]
def s51 : Array (Fin 64) := #[8,17,26,44,53,62]
def s52 : Array (Fin 64) := #[15,31,63]
def s53 : Array (Fin 64) := #[16,33,50]
def s54 : Array (Fin 64) := #[18,37,56]
def s56 : Array (Fin 64) := #[7,15,31,39,55,63]
def s61 : Array (Fin 64) := #[9,19,39,49]
def s68 : Array (Fin 64) := #[29,59]
def s70 : Array (Fin 64) := #[47]
def s72 : Array (Fin 64) := #[13,27,41,55]
def s74 : Array (Fin 64) := #[23,47]
def s77 : Array (Fin 64) := #[20,41,62]
def s80 : Array (Fin 64) := #[35]
def s83 : Array (Fin 64) := #[8,17,26,44,62]
def s85 : Array (Fin 64) := #[11,23,29,35,47,59]
def s88 : Array (Fin 64) := #[11,23,29,35,47,53,59]
def s93 : Array (Fin 64) := #[5,17,41,53]
def s94 : Array (Fin 64) := #[19,29,59]
def s95 : Array (Fin 64) := #[9,39,49]
end OriginalChairOwnersAndMenus
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
section
namespace OriginalBoard8
open Finset
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
def y (s : Cell) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 32, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 32, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 32, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 32, w d i (q i)) =
    ∑ d ∈ Icc 1 32, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/-- All 64 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
theorem wholeOriginalBoardCeiling (q : Board) (scale : ℤ) (w : Wage)
    (allowed : Cell → Cell → Prop) (held : ∀ i, allowed i (q i))
    (rows cols : Cell → ℤ) (lo : ℕ → ℤ)
    (priceCheck : ∀ i s, allowed i s → prize scale w i s ≤ rows i + cols s)
    (billCheck : ∀ d ∈ Icc 1 32, lo d ≤ bank scale w q d) :
    scale * original q ≤ ((∑ i, rows i) + ∑ s, cols s) - ∑ d ∈ Icc 1 32, lo d := by
  rw [exactPayroll]
  have rp := Finset.sum_le_sum (s := (univ : Finset Cell)) (fun i _ => priceCheck i (q i) (held i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp q cols] at rp
  exact sub_le_sub rp (Finset.sum_le_sum billCheck)

/-- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
theorem upperFromScaledPhysicalGrid (q : Board) (scale cap score : ℤ)
    (positive : 0 < scale) (four : original q = 4 * score)
    (paid : scale * original q ≤ cap) (bound : cap < scale * 550472) :
    original q ≤ 550468 := by
  have sm : original q < 550472 := by
    by_contra hn
    have v : 0 ≤ original q - 550472 := by omega
    nlinarith only [mul_nonneg (le_of_lt positive) v, paid, bound]
  omega

end OriginalBoard8
end

section
namespace RealPhysicalAxis8
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (7*j+1)).all fun z =>
   (List.range 8).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (7*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/-- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 8) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 7*j := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [zs]
      have h := (cs j).isLt
      omega
  have inv : ∀ j ≤ n, get pot j (z j) ≤ get pot 0 0 + ∑ k ∈ range j, get rows k (cs k).val := by
    intro j
    induction j with
    | zero => intro _; simp [z]
    | succ j ih =>
      intro h
      have old := ih (by omega)
      have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j
        (List.mem_range.mpr (by omega))) (z j) (List.mem_range.mpr (by have := small j; omega)))
        (cs j).val (List.mem_range.mpr (cs j).isLt)
      have hnext : get pot (j+1) (z j+(cs j).val) ≤ get pot j (z j) + get rows j (cs j).val :=
        of_decide_eq_true entry
      rw [zs, Finset.sum_range_succ]
      linarith only [old, hnext]
  have term := List.all_eq_true.mp endOK (z n) (List.mem_range.mpr (by have := small n; omega))
  have floor' : floor ≤ tax rate shift (z n) + get pot n (z n) - get pot 0 0 := of_decide_eq_true term
  change floor ≤ tax rate shift (z n) + _
  linarith only [floor', inv n le_rfl]
end RealPhysicalAxis8
end

section
namespace OriginalBoard8.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 8 :=
 if a then ⟨s.val % 8, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 8, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-7 := by cases a <;> rfl
def supported (n : ℕ) (which : ℕ → Cell) : Finset Cell := (range n).image which
def separate (n : ℕ) (which : ℕ → Cell) : Prop :=
 ∀i∈range n, ∀j∈range n, which i=which j → i=j
theorem listedSum (d n m : ℕ) (free fixed : ℕ → Cell)
    (cover : labels d = supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (different : separate n free) (differentFixed : separate m fixed)
    (v : Cell → ℤ) :
    (∑i∈labels d,v i)=(∑j∈range n,v (free j))+(∑k∈range m,v (fixed k)) := by
 rw [cover,Finset.sum_union apart]
 unfold supported
 rw [Finset.sum_image different,Finset.sum_image differentFixed]
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalAxis8.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalAxis8.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalAxis8.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalAxis8.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-7*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/-- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
theorem oneAxis (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows pot : RealPhysicalAxis8.Table) (rate shift floor : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-7*(n:ℤ)=shift)
    (check : RealPhysicalAxis8.paid n rate shift floor rows pot=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 8 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalAxis8.valid n rate shift floor rows pot check cs
 rw [sum,actualFees]
 exact valid
end OriginalBoard8.SharedBank
end

section
namespace RealPhysicalAxis8.SelfPaid
open Finset
def look (v : Array ℤ) (z : ℕ) : ℤ := v[z]?.getD 0
theorem foldMinStart (l : List ℤ) (v : ℤ) : l.foldl min v ≤ v := by
 induction l generalizing v with
 | nil => rfl
 | cons a t ih => exact (ih (min v a)).trans (min_le_left _ _)
theorem foldMinMember (l : List ℤ) (v x : ℤ) (hx : x∈l) : l.foldl min v ≤ x := by
 induction l generalizing v with
 | nil => simp at hx
 | cons a t ih =>
   rcases List.mem_cons.mp hx with same|after
   · subst x
     exact (foldMinStart t _).trans (min_le_right _ _)
   · exact ih _ after
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 8) : ℤ :=
 if c.val≤z ∧ z-c.val≤7*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (7*(j+1)+1) =>
   ((List.finRange 8).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤7*j) (c : Fin 8) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<7*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 8).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (7*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 8)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤7*j := by
   induction j with
   | zero => simp [z]
   | succ j ih => rw [step]; have := (cs j).isLt; omega
 have paid (j : ℕ) : look (compute rows large j) (z j) ≤ ∑k∈range j,get rows k (cs k).val := by
   induction j with
   | zero => simp [compute,z,look]
   | succ j ih =>
     rw [step,Finset.sum_range_succ]
     have arc := oneLegalStep rows large j (z j) (maxZ j) (cs j)
     linarith only [arc,ih]
 have ht:=List.all_eq_true.mp cert (z n) (List.mem_range.mpr (by have := maxZ n; omega))
 have endPrice : floor≤tax rate shift (z n)+look (compute rows large n) (z n) := of_decide_eq_true ht
 change floor ≤ tax rate shift (z n) + _
 linarith only [endPrice,paid n]
end RealPhysicalAxis8.SelfPaid
end
end
section
section
namespace OriginalBoard8.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalAxis8.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-7*(n:ℤ)=shift)
    (check : RealPhysicalAxis8.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 8 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalAxis8.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalAxis8.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalAxis8.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalAxis8.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalAxis8.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalAxis8.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.StaticAssignments
open Finset
def freeTiles (p : Finset Cell) : Finset Cell := univ \ p
def available (p : Finset Cell) (seat : Cell→Cell) : Finset Cell := univ \ p.image seat
theorem unusedExactly (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (fixed : ∀i∈p,q i=seat i) : (freeTiles p).image q = available p seat := by
 classical
 ext t
 constructor
 · intro h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro bad
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp bad
   have e : j=i := q.injective ((fixed j hj).trans he)
   exact (Finset.mem_sdiff.mp hi).2 (e ▸ hj)
 · intro h
   let i:=q.symm t
   have e : q i=t := q.apply_symm_apply t
   apply Finset.mem_image.mpr ⟨i,?_,e⟩
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro hi
   have ht : t∈p.image seat := Finset.mem_image.mpr ⟨i,hi,(fixed i hi).symm.trans e⟩
   exact (Finset.mem_sdiff.mp h).2 ht
theorem actualMatchingBound (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (income : Cell→Cell→ℤ) (rows cols : Cell→ℤ) (permit : Cell→Cell→Bool)
 (fixed : ∀i∈p,q i=seat i) (legal : ∀i∈freeTiles p,permit i (q i)=true)
 (priced : ∀i∈freeTiles p,∀s∈available p seat, permit i s=true → income i s ≤ rows i+cols s) :
 (∑i,income i (q i)) ≤
 (∑i∈p,income i (seat i))+(∑i∈freeTiles p,rows i)+(∑s∈available p seat,cols s) := by
 classical
 have used:=unusedExactly q p seat fixed
 have ar (i:Cell) (h:i∈freeTiles p) : q i∈available p seat := by
   rw [←used]
   exact Finset.mem_image.mpr ⟨_,h,rfl⟩
 have lo := Finset.sum_le_sum (s:=freeTiles p) (fun i hi=>priced i hi (q i) (ar i hi) (legal i hi))
 rw [Finset.sum_add_distrib] at lo
 have same : (∑s∈available p seat,cols s)=∑i∈freeTiles p,cols (q i) := by
   rw [←used,Finset.sum_image]
   exact fun a _ b _ eq=>q.injective eq
 have frozen : (∑i∈p,income i (q i))=∑i∈p,income i (seat i) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [fixed i hi]
 have all : (∑i∈p,income i (q i))+(∑i∈freeTiles p,income i (q i))=∑i,income i (q i) :=
   Finset.sum_add_sum_compl p _
 rw [←all,frozen,same]
 linarith only [lo]
end OriginalBoard8.StaticAssignments
end

section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
structure Frame where
 pinned : Finset Cell
 atSeat : Array Cell
def Frame.pos (f : Frame) (i : Cell) : Cell := f.atSeat[i.val]?.getD 0
def Frame.holds (f : Frame) (q : Board) := ∀i∈f.pinned,q i=f.pos i
def Frame.open (f : Frame) (s : Cell) : Bool := decide (s∈StaticAssignments.available f.pinned f.pos)
theorem Frame.trueFreeSeat (f:Frame) (q:Board) (h:f.holds q)
 (i:Cell) (outside:i∉f.pinned) : f.open (q i)=true := by
 unfold Frame.open
 apply decide_eq_true
 rw [←StaticAssignments.unusedExactly q f.pinned f.pos h]
 exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
structure Donors where
 unpinned : Array Cell
 pinned : Array Cell
 inv : Array ℕ
def Donors.free (p:Donors) (j:ℕ) : Cell := p.unpinned[j]?.getD 0
def Donors.frozen (p:Donors) (j:ℕ) : Cell := p.pinned[j]?.getD 0
def Donors.slot (p:Donors) (i:Cell) := p.inv[i.val]?.getD p.unpinned.size
def Donors.truth (p:Donors) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported p.unpinned.size p.free ∪ supported p.pinned.size p.frozen ∧
 Disjoint (supported p.unpinned.size p.free) (supported p.pinned.size p.frozen) ∧
 separate p.unpinned.size p.free ∧ separate p.pinned.size p.frozen ∧
 (∀j∈range p.pinned.size,p.frozen j∈f.pinned) ∧
 (∀i:Cell,∀k:Fin p.unpinned.size,i=p.free k.val ↔ k.val=p.slot i)
instance Donors.decision (p:Donors) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold Donors.truth separate
 infer_instance
structure AxisPrices where
 p : Donors
 a : Bool
 rows : RealPhysicalAxis8.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-7*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalAxis8.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
instance AxisPrices.numericDecision (v:AxisPrices) (f:Frame) (rate:ℤ) : Decidable (v.numerics f rate) := by
 unfold AxisPrices.numerics
 infer_instance
theorem AxisPrices.truePayout (v:AxisPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (v.p.truth f d)=true) (checked : decide (v.numerics f rate)=true) :
 v.floor≤rate*(∑i∈labels d,signed v.a (q i))^2+∑i,v.fee i (q i) := by
 have hp:=of_decide_eq_true correct
 obtain ⟨cover,apart,df,dx,pinned,index⟩:=hp
 obtain ⟨shift,paid⟩:=of_decide_eq_true checked
 have z:=oneAxisWithoutPotentials q d v.p.unpinned.size v.p.pinned.size v.p.free v.p.frozen (fun j=>f.pos (v.p.frozen j)) v.a v.rows rate v.shift v.floor v.large cover apart df dx
      (fun j hj=>held _ (pinned j hj)) shift paid
 simp_rw [recoverPhysicalCoordinateTax v.p.unpinned.size v.p.free v.p.slot v.rows v.a index] at z
 exact z
end OriginalBoard8.Tariffs
end
end
section
section
namespace OriginalBoard8
open Finset
def openSeat (s : Cell) : Bool := s != 0 && s != 7 && s != 56 && s != 63
theorem physicalOpenSeat (q : Board) (p i : Cell) (hor : q 59 = 0) (opp : q 29 = 63)
    (a : q 47 = 7) (b : q p = 56) (i60 : i ≠ 59) (i30 : i ≠ 29)
    (i48 : i ≠ 47) (ip : i ≠ p) : openSeat (q i) = true := by
  have n0 : q i ≠ 0 := fun h => i60 (q.injective (h.trans hor.symm))
  have n7 : q i ≠ 7 := fun h => i48 (q.injective (h.trans a.symm))
  have n56 : q i ≠ 56 := fun h => ip (q.injective (h.trans b.symm))
  have n63 : q i ≠ 63 := fun h => i30 (q.injective (h.trans opp.symm))
  simp [openSeat, n0, n7, n56, n63]
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def physicalPairRow (rate fixedX fixedY floor : ℤ) (w v : Array ℤ) (s : Cell) : Bool :=
  if openSeat s then (List.finRange 64).all fun t =>
    if openSeat t && s != t then decide (floor ≤ physicalPairBill rate fixedX fixedY w v s t) else true
  else true
theorem checkedPhysicalPair (rate fixedX fixedY floor : ℤ) (w v : Array ℤ)
    (paid : ∀ s : Cell, physicalPairRow rate fixedX fixedY floor w v s = true)
    (s t : Cell) (hs : openSeat s = true) (ht : openSeat t = true) (hne : s ≠ t) :
    floor ≤ physicalPairBill rate fixedX fixedY w v s t := by
  have row := paid s
  simp only [physicalPairRow, hs, if_true] at row
  have entry := List.all_eq_true.mp row t (List.mem_finRange t)
  simpa [ht, hne] using entry
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end OriginalBoard8
end

section
namespace OriginalBoard8.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 64).all fun t =>
      if acceptB t && s != t then decide (floor ≤ physicalPairBill rate u v w z s t) else true
    else true
theorem pairPhysicalSum (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (axis : Cell → ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j) :
    (∑i∈labels d,axis (q i))=(∑j∈range m,axis (chairs j))+axis (q a)+axis (q b) := by
  rw [listedSum _ _ _ _ _ cover apart different differentFixed]
  have h : (∑j∈range m,axis (q (fixed j)))=∑j∈range m,axis (chairs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pin j hj]
  rw [h]
  simp [Finset.sum_range_succ,pairLabels] <;> ring
/-- The caller supplies only the ordinary per-seat pair inequality; both donors are
real distinct numbered tiles, with true pin offsets and actual possible chairs. -/
theorem onePair (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (acceptA acceptB : Cell→Bool) (w z : Array ℤ) (rate u v floor : ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j)
    (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v)
    (ne : a≠b) (okA : acceptA (q a)=true) (okB : acceptB (q b)=true)
    (check : ∀s:Cell, pairSeatRows acceptA acceptB rate u v floor w z s=true) :
    floor ≤ rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,twoRowFee a b w z i (q i) := by
  have sx:=pairPhysicalSum q d m a b fixed chairs x cover apart different differentFixed pin
  have sy:=pairPhysicalSum q d m a b fixed chairs y cover apart different differentFixed pin
  rw [offX] at sx
  rw [offY] at sy
  rw [sx,sy,exactTwoRowPayroll]
  have nr : q a ≠ q b := fun bad => ne (q.injective bad)
  have visible:=check (q a)
  simp only [pairSeatRows,okA,if_true] at visible
  have entry:=List.all_eq_true.mp visible (q b) (List.mem_finRange _)
  simpa [okB,nr,physicalPairBill,add_assoc] using entry
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
structure PairPrices where
 a : Cell
 b : Cell
 fixed : Array Cell
 wageA : Array ℤ
 wageB : Array ℤ
 offX : ℤ
 offY : ℤ
 floor : ℤ
def PairPrices.frozen (p:PairPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def PairPrices.fee (p:PairPrices) : Cell→Cell→ℤ := twoRowFee p.a p.b p.wageA p.wageB
def PairPrices.truth (p:PairPrices) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported 2 (pairLabels p.a p.b) ∪ supported p.fixed.size p.frozen ∧
 Disjoint (supported 2 (pairLabels p.a p.b)) (supported p.fixed.size p.frozen) ∧
 separate 2 (pairLabels p.a p.b) ∧ separate p.fixed.size p.frozen ∧
 (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧ p.a≠p.b ∧ p.a∉f.pinned ∧ p.b∉f.pinned
instance PairPrices.truthDecision (p:PairPrices) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold PairPrices.truth separate
 infer_instance
def PairPrices.numerics (p:PairPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
 ∀s:Cell, pairSeatRows f.open f.open rate p.offX p.offY p.floor p.wageA p.wageB s=true
instance PairPrices.numericDecision (p:PairPrices) (f:Frame) (rate:ℤ) : Decidable (p.numerics f rate) := by
 unfold PairPrices.numerics
 infer_instance
theorem PairPrices.truePayout (p:PairPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (p.truth f d)=true) (checked : decide (p.numerics f rate)=true) :
 p.floor≤rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,p.fee i (q i) := by
 obtain ⟨cover,apart,df,dx,pinned,distinct,freeA,freeB⟩:=of_decide_eq_true correct
 obtain ⟨sx,sy,rows⟩:=of_decide_eq_true checked
 exact onePair q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) f.open f.open p.wageA p.wageB rate p.offX p.offY p.floor
   cover apart df dx (fun j hj=>held _ (pinned j hj)) sx sy distinct (f.trueFreeSeat q held p.a freeA) (f.trueFreeSeat q held p.b freeB) rows
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.SharedBank
open Finset
def singleFee (a : Cell) (rate u v : ℤ) (i s : Cell) : ℤ :=
 if i=a then -(rate*((u+x s)^2+(v+y s)^2)) else 0
theorem physicalFixedTotal (q : Board) (m:ℕ) (fixed chairs : ℕ→Cell)
    (pin : ∀j∈range m,q (fixed j)=chairs j) (coord : Cell→ℤ) :
    (∑j∈range m,coord (q (fixed j)))=∑j∈range m,coord (chairs j) := by
 apply sum_congr rfl
 intro j hj
 rw [pin j hj]
theorem singlePhysicalCoordinate (q : Board) (d m : ℕ) (a : Cell)
 (fixed chairs : ℕ→Cell) (coord : Cell→ℤ)
 (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=(∑j∈range m,coord (chairs j))+coord (q a) := by
 have one : separate 1 (fun _=>a) := by
   intro i hi j hj _
   simp at hi hj
   omega
 rw [listedSum _ _ _ _ _ cover apart one differentFixed,physicalFixedTotal q m fixed chairs pin coord]
 simp [add_comm]
theorem everySingleDonorIsExact (q : Board) (d m : ℕ) (a : Cell) (fixed chairs : ℕ→Cell)
 (rate u v : ℤ) (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j)
 (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v) :
 rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,singleFee a rate u v i (q i) = 0 := by
 have sx:=singlePhysicalCoordinate q d m a fixed chairs x cover apart differentFixed pin
 have sy:=singlePhysicalCoordinate q d m a fixed chairs y cover apart differentFixed pin
 rw [offX] at sx
 rw [offY] at sy
 rw [sx,sy]
 simp [singleFee]
theorem allFrozenPhysicalCoordinate (q : Board) (d m : ℕ) (fixed chairs : ℕ→Cell)
 (coord : Cell→ℤ) (cover:labels d=supported m fixed) (different : separate m fixed)
 (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=∑j∈range m,coord (chairs j) := by
 rw [cover]
 unfold supported
 rw [Finset.sum_image different,physicalFixedTotal q m fixed chairs pin coord]
end OriginalBoard8.SharedBank
end
end
section
section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
structure FrozenPrices where
 fixed : Array Cell
 offX : ℤ
 offY : ℤ
def FrozenPrices.frozen (p:FrozenPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def FrozenPrices.anchors (p:FrozenPrices) (f:Frame) : Prop :=
 separate p.fixed.size p.frozen ∧ (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY
instance FrozenPrices.anchorDecision (p:FrozenPrices) (f:Frame) : Decidable (p.anchors f) := by
 unfold FrozenPrices.anchors separate; infer_instance
def FrozenPrices.frozenOK (p:FrozenPrices) (f:Frame) (d:ℕ) : Bool :=
 decide (p.anchors f ∧ labels d=supported p.fixed.size p.frozen)
def FrozenPrices.onlyOne (p:FrozenPrices) (f:Frame) (d:ℕ) (a:Cell) : Bool :=
 decide (p.anchors f ∧ labels d=supported 1 (fun _=>a)∪supported p.fixed.size p.frozen ∧
  Disjoint (supported 1 (fun _=>a)) (supported p.fixed.size p.frozen))
def physicalSquare (d:ℕ) (q:Board) :=
 (∑i∈labels d,x (q i))^2 + (∑i∈labels d,y (q i))^2
theorem FrozenPrices.allFixed (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ)
  (held:f.holds q) (ok:p.frozenOK f d=true) :
  physicalSquare d q=p.offX^2+p.offY^2 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover⟩:=of_decide_eq_true ok
 unfold physicalSquare
 rw [allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) x cover df (fun j hj=>held _ (pinned j hj)),sx,
     allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) y cover df (fun j hj=>held _ (pinned j hj)),sy]
theorem FrozenPrices.oneFree (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ) (a:Cell) (rate:ℤ)
 (held:f.holds q) (ok:p.onlyOne f d a=true) :
 rate*physicalSquare d q+∑i,singleFee a rate p.offX p.offY i (q i)=0 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover,apart⟩:=of_decide_eq_true ok
 exact everySingleDonorIsExact q d p.fixed.size a p.frozen (fun j=>f.pos (p.frozen j))
    rate p.offX p.offY cover apart df (fun j hj=>held _ (pinned j hj)) sx sy
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8
open Finset
theorem oddCentroidSquarePaysParity (v : ℤ) (k : ℕ) :
    (↑(k%2) : ℤ) ≤ (2*v-7*(k:ℤ))^2 := by
  by_cases h : k%2=0
  · rw [h]; simpa using sq_nonneg (2*v-7*(k:ℤ))
  · have one : k%2=1 := by omega
    have ne : 2*v-7*(k:ℤ) ≠ 0 := by omega
    have pos := sq_pos_of_ne_zero ne
    rw [one]; exact_mod_cast (show (1:ℤ) ≤ (2*v-7*(k:ℤ))^2 by omega)
theorem translatedAxisSum (S : Finset Cell) (v : Cell → ℤ) :
    (∑ i ∈ S, (2*v i-7)) = 2*(∑ i ∈ S, v i) - 7*(S.card:ℤ) := by
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum]
  simp [mul_comm]
theorem freeAxisFloor (S : Finset Cell) (v : Cell → ℤ) :
    (↑(S.card%2):ℤ) ≤ (∑ i ∈ S, (2*v i-7))^2 := by
  rw [translatedAxisSum]; exact oddCentroidSquarePaysParity _ _
theorem everyUnpricedDivisorFloor (d : ℕ) (q : Board) (scale : ℤ) (pos : 0 ≤ scale) :
    scale * ((d.totient:ℤ) * (2*(↑((labels d).card%2):ℤ))) ≤ scale*scatter d q := by
  have a : (↑((labels d).card%2):ℤ) ≤ (∑ i ∈ labels d, x (q i))^2 :=
    freeAxisFloor (labels d) (fun i => ((q i).val / 8 : ℕ))
  have b : (↑((labels d).card%2):ℤ) ≤ (∑ i ∈ labels d, y (q i))^2 :=
    freeAxisFloor (labels d) (fun i => ((q i).val % 8 : ℕ))
  have z : 2*(↑((labels d).card%2):ℤ) ≤
      (∑ i ∈ labels d, x (q i))^2 + (∑ i ∈ labels d, y (q i))^2 := by linarith only [a,b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (Int.natCast_nonneg _)) pos
end OriginalBoard8
end

section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
inductive Tariff where
 | parity
 | frozen (p:FrozenPrices)
 | one (p:FrozenPrices) (a:Cell)
 | two (p:PairPrices)
 | axes (ax ay:AxisPrices)
def Tariff.wage (t:Tariff) (rate:ℤ) (i s:Cell) : ℤ :=
 match t with
 | .parity | .frozen _ => 0
 | .one p a => singleFee a rate p.offX p.offY i s
 | .two p => p.fee i s
 | .axes ax ay => ax.fee i s+ay.fee i s
def Tariff.floor (t:Tariff) (d:ℕ) (rate:ℤ) : ℤ := match t with
 | .parity => rate*(2*(((labels d).card % 2:ℕ):ℤ))
 | .frozen p => rate*(p.offX^2+p.offY^2)
 | .one _ _ => 0
 | .two p => p.floor
 | .axes ax ay => ax.floor+ay.floor
def Tariff.accept (t:Tariff) (f:Frame) (d:ℕ) (rate:ℤ) : Bool := match t with
 | .parity => true
 | .frozen p => p.frozenOK f d
 | .one p a => p.onlyOne f d a
 | .two p => decide (p.truth f d ∧ p.numerics f rate)
 | .axes ax ay => decide (ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate)
theorem Tariff.everyFeeIsGenuine (t:Tariff) (f:Frame) (q:Board) (d:ℕ) (rate:ℤ)
 (nonneg:0≤rate) (held:f.holds q) (ok:t.accept f d rate=true) :
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i) := by
 cases t with
 | parity =>
    have a:=freeAxisFloor (labels d) (fun i=>(↑((q i).val / 8):ℤ))
    have b:=freeAxisFloor (labels d) (fun i=>(↑((q i).val % 8):ℤ))
    change _≤(∑i∈labels d,x (q i))^2 at a
    change _≤(∑i∈labels d,y (q i))^2 at b
    have z : 2*(((labels d).card%2:ℕ):ℤ)≤physicalSquare d q := by unfold physicalSquare; linarith only [a,b]
    simpa [Tariff.floor,Tariff.wage] using mul_le_mul_of_nonneg_left z nonneg
 | frozen p =>
    have e:=p.allFixed f q d held ok
    simp [Tariff.floor,Tariff.wage,e]
 | one p a =>
    exact le_of_eq (p.oneFree f q d a rate held ok).symm
 | two p =>
    have checks:p.truth f d ∧ p.numerics f rate:=of_decide_eq_true ok
    exact p.truePayout f d rate q held (decide_eq_true checks.1) (decide_eq_true checks.2)
 | axes ax ay =>
    have checks : ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate :=
      of_decide_eq_true ok
    obtain ⟨axisX,axisY,axp,axc,ayp,ayc⟩:=checks
    have px:=ax.truePayout f d rate q held (decide_eq_true axp) (decide_eq_true axc)
    have py:=ay.truePayout f d rate q held (decide_eq_true ayp) (decide_eq_true ayc)
    simp only [signed,axisX,Bool.false_eq_true,if_false] at px
    simp only [signed,axisY,if_true] at py
    simp only [Tariff.floor,Tariff.wage,physicalSquare,Finset.sum_add_distrib]
    linarith only [px,py]
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
def Tariff.pays (p:Tariff) (i:Cell) : Bool := match p with
 | .parity | .frozen _ => false
 | .one _ a => i==a
 | .two p => i==p.a || i==p.b
 | .axes ax ay => decide (ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size)
theorem Tariff.nothingFromOtherTiles (p:Tariff) (r:ℤ) (i s:Cell) (h:p.pays i=false) :
 p.wage r i s=0 := by
 cases p with
 | parity => rfl
 | frozen f => rfl
 | one f a =>
    have no:i≠a:=by simpa [Tariff.pays] using h
    simp [Tariff.wage,singleFee,no]
 | two p =>
    have no:i≠p.a ∧ i≠p.b := by simpa [Tariff.pays] using h
    simp [Tariff.wage,PairPrices.fee,twoRowFee,no.1,no.2]
 | axes ax ay =>
    have z:¬(ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size) := by simpa [Tariff.pays] using h
    have x:¬ax.p.slot i<ax.p.unpinned.size:=fun bad=>z (Or.inl bad)
    have y:¬ay.p.slot i<ay.p.unpinned.size:=fun bad=>z (Or.inr bad)
    simp [Tariff.wage,AxisPrices.fee,singleAxisDue,x,y]
structure Sheet where
 frame : Frame
 scale : ℤ
 rows : Array ℤ
 cols : Array ℤ
 banks : Array Tariff
 menu : Array (Array ℕ)
 allowedSeats : Array ℕ
def Sheet.row (c:Sheet) (i:Cell) := c.rows[i.val]?.getD 0
def Sheet.col (c:Sheet) (s:Cell) := c.cols[s.val]?.getD 0
def Sheet.purse (c:Sheet) (d:ℕ) := c.banks[d]?.getD .parity
def Sheet.contributors (c:Sheet) (i:Cell) : Finset ℕ := (c.menu[i.val]?.getD #[]).toList.toFinset
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 33,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 32).filter (fun d=>(c.purse d).pays i=true)
instance Sheet.menuDecidable (c:Sheet) : Decidable c.exactMenu := by unfold Sheet.exactMenu; infer_instance
def Sheet.salary (c:Sheet) (i s:Cell) :=
 c.scale*fastMass i*(x s^2+y s^2)+∑d∈c.contributors i,c.pay d i s
theorem Sheet.trueSalary (c:Sheet) (i s:Cell) (ok:decide c.exactMenu=true) :
 prize c.scale c.pay i s=c.salary i s := by
 have menu:=of_decide_eq_true ok i
 unfold prize Sheet.salary moment
 rw [trueMass,menu]
 rw [←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd hn
 by_cases h:(c.purse d).pays i=true
 · exact (hn (Finset.mem_filter.mpr ⟨hd,h⟩)).elim
 · exact (c.purse d).nothingFromOtherTiles (c.rate d) i s (by cases hh:(c.purse d).pays i <;> simp_all)
end OriginalBoard8.Tariffs
end
end
section
section
open scoped BigOperators
open Finset
namespace OriginalGridArithmetic
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 8 : ℕ)
def row (s : Cell) : ℤ := (s.val / 8 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 7) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 7)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*7 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 7)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 28 * (∑ i ∈ s,f i) + (s.card : ℤ)*49 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 28*f i + 49) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-7)^2)-(∑i ∈ s,(2*f i-7))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 32, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-7)^2+(2*column (q i)-7)^2)) -
       (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-7))^2+(∑ i ∈ labels d,(2*column (q i)-7))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
theorem strictHighReallyPaysNextWholeScore (q : Board) (h : 550468 < registered q) :
    550472 ≤ registered q := by rw [genuineCenteredValueIsFourTimesAnInteger] at h ⊢; omega
end OriginalGridArithmetic
end

section
namespace OriginalBoard8.Tariffs
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^64-1)).testBit s.val
def Sheet.allows (c:Sheet) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else c.frame.open s && c.extra i s
theorem Sheet.permitted (c:Sheet) (q:Board) (hf:c.frame.holds q)
 (hr:∀i,c.extra i (q i)=true) (i:Cell) : c.allows i (q i)=true := by
 by_cases h:i∈c.frame.pinned
 · simp [Sheet.allows,h,hf i h]
 · simp [Sheet.allows,h,c.frame.trueFreeSeat q hf i h,hr]
def Sheet.rowOK (c:Sheet) (i:Cell) : Bool :=
 decide (∀s:Cell,c.allows i s=true → c.salary i s≤c.row i+c.col s)
def Sheet.low (c:Sheet) (d:ℕ) := (c.purse d).floor d (c.rate d)
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 32,c.low d
theorem Sheet.genuineCap (c:Sheet) (q:Board) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 32, (c.purse d).accept c.frame d (c.rate d)=true) :
 c.scale*original q≤c.total := by
 apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q held perm) c.row c.col c.low
 · intro i s h
   rw [c.trueSalary i s menu]
   exact of_decide_eq_true (rows i) s h
 · intro d hd
   have interval:=Finset.mem_Icc.mp hd
   have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
   have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
   have nonneg : 0≤c.rate d:=by rw [rate]; positivity
   have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held (bills d hd)
   change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
   rw [←mul_assoc,←rate]
   exact p
theorem Sheet.originalBound (c:Sheet) (q:Board) (goal:ℤ) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 32, (c.purse d).accept c.frame d (c.rate d)=true)
 (h:c.total<c.scale*(4*(goal+1))) : original q≤4*goal := by
 have b:=c.genuineCap q pos held perm menu rows bills
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b h)
 have four : original q=4*OriginalGridArithmetic.original q := OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 64).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
theorem Sheet.trueRow (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i:Cell) (h:c.simpleRow m i=true) : c.rowOK i=true := by
 apply decide_eq_true;intro s hs
 have allowed:c.quickAllow m i s=true:=(c.allowCorrect m ok i s).symm.trans hs
 have cell:=List.all_eq_true.mp h s (List.mem_finRange s)
 simpa [allowed] using cell
def Tariff.quickAccept (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) : Bool :=
 match p with
 | .two v => decide (v.truth f d ∧
   (∑j∈range v.fixed.size,x (f.pos (v.frozen j)))=v.offX ∧
   (∑j∈range v.fixed.size,y (f.pos (v.frozen j)))=v.offY ∧
   ∀s:Cell,pairSeatRows (mb m) (mb m) rate v.offX v.offY v.floor v.wageA v.wageB s=true)
 | _ => p.accept f d rate
theorem Tariff.quickCorrect (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) (ok:f.matches m) :
 p.accept f d rate=p.quickAccept f m d rate := by
 have ident:f.open=mb m:=funext ok
 cases p <;> try rfl
 simp only [Tariff.accept,Tariff.quickAccept,PairPrices.numerics,ident]
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs.Invoices
open Finset
def tile (j k:Fin 8):Cell:=⟨8*j.val+k.val,by omega⟩
def divisor (j:Fin 8)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidPage (c:Sheet)(m:Nat)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>c.simpleRow m (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d))
theorem pageCover (c:Sheet)(m:Nat)(g:ℤ)(all:∀j:Fin 8,paidPage c m j=true)
 (seats:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(g+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*g:=by
 apply c.originalBound q g pos p h men _ _ low
 · intro i
   let j:Fin 8:=⟨i.val/8,by omega⟩
   let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
   obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
   have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
   have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
   exact c.trueRow _ seats _ (eq ▸ fine)
 · intro d hd
   obtain ⟨lo,hi⟩:=mem_Icc.mp hd
   let j:Fin 8:=⟨(d-1)/4,by omega⟩
   let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
   obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
   have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
   have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
   dsimp only at fine
   rw [eq] at fine
   rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
end OriginalBoard8.Tariffs.Invoices
end
end
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset SharedBank
def survivingRow (c:Sheet)(m:Nat)(seats:Cell→List Cell)(i:Cell):Bool:=
 (seats i).all fun s=>if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
def survivingPage (c:Sheet)(m:Nat)(seats:Cell→List Cell)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d))
theorem trueConditionedUpper(c:Sheet)(m:Nat)(seats:Cell→List Cell)(goal:ℤ)(q:Board)
    (all:∀j:Fin 8,survivingPage c m seats j=true)
    (valid:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
    (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(board:∀i,q i∈seats i):original q≤4*goal:=by
 have core:c.scale*original q≤c.total:=by
   apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>s∈seats i ∧ c.allows i s=true) (fun i=>⟨board i,c.permitted q f h i⟩) c.row c.col c.low
   · intro i s ih
     let j:Fin 8:=⟨i.val/8,by omega⟩
     let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
     obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
     have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
     have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
     change survivingRow c m seats (tile j k)=true at ok
     rw [index] at ok
     have sm:=List.all_eq_true.mp ok s ih.1
     have allowed:c.quickAllow m i s=true:=(c.allowCorrect m valid i s).symm.trans ih.2
     rw [c.trueSalary i s men]
     simpa [allowed] using sm
   · intro d hd
     obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
     let j:Fin 8:=⟨(d-1)/4,by omega⟩
     let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
     obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
     have paid:=List.all_eq_true.mp bills k (List.mem_finRange k)
     have index:divisor j k=d:=by dsimp [divisor,j,k];omega
     dsimp only at paid
     rw [index] at paid
     have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
     have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
     have nonnegative:0≤c.rate d:=by rw [rate];positivity
     rw [←Tariff.quickCorrect _ c.frame m _ _ valid] at paid
     have b:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonnegative f paid
     change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
     rw [←mul_assoc,←rate]
     exact b
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt core low)
 have four:original q=4*OriginalGridArithmetic.original q:=OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end OriginalBoard8.Tariffs.Invoices
end
section
namespace OriginalBoard8.Coverage
abbrev Pin:=Cell×Cell
abbrev CoverMask:=Cell×Nat
def holdsPins(q:Board)(p:List Pin):Prop:=∀z∈p,q z.1=z.2
def holdsMasks(q:Board)(p:List CoverMask):Prop:=∀z∈p,z.2.testBit (q z.1).val=true
def permit (p:List Pin)(i s:Cell):Bool:=p.all fun z=>if i=z.1 then decide (s=z.2) else decide (s≠z.2)
theorem permitted(q:Board)(p:List Pin)(h:holdsPins q p)(i:Cell):permit p i (q i)=true:=by
 apply List.all_eq_true.mpr
 intro z hz
 by_cases e:i=z.1
 · simpa only [e,if_true,decide_eq_true_eq] using h z hz
 · simp only [e,if_false,decide_eq_true_eq]
   exact fun bad=>e (q.injective (bad.trans (h z hz).symm))
def prior (p:List CoverMask)(i s:Cell):Bool:=p.all fun z=>if i=z.1 then z.2.testBit s.val else true
theorem seen(q:Board)(p:List CoverMask)(h:holdsMasks q p)(i:Cell):prior p i (q i)=true:=by
 apply List.all_eq_true.mpr
 intro z hz
 by_cases e:i=z.1
 · simpa only [e,if_true] using h z hz
 · simp only [e,if_false]
structure Child where
 mask:Nat
 onlySeat:Option Cell
 row:Nat
deriving Inhabited
inductive Node where
 | leaf (name:Nat)
 | split (owner:Cell)(edges:List Child)
deriving Inhabited
structure Atlas where
 nodes:Array Node
 masks:Array (List CoverMask)
def Atlas.node(t:Atlas)(i:Nat):Node:=(t.nodes[i]?).getD (.leaf 0)
def Atlas.book(t:Atlas)(i:Nat):List CoverMask:=(t.masks[i]?).getD []
def Child.safe(c:Child):Bool:=match c.onlySeat with
 | none=>true
 | some a=>(List.finRange 64).all fun s=>if c.mask.testBit s.val then decide (s=a)else true
def Child.extend(c:Child)(i:Cell)(p:List Pin):List Pin:=match c.onlySeat with
 | none=>p
 | some a=>(i,a)::p
theorem Child.remains(c:Child)(i:Cell)(q:Board)(p:List Pin)(hp:holdsPins q p)
 (ok:c.safe=true)(inMask:c.mask.testBit (q i).val=true):holdsPins q (c.extend i p):=by
 cases ce:c.onlySeat with
 | none=>simpa only [extend,ce] using hp
 | some a=>
  have h:(List.finRange 64).all (fun s=>if c.mask.testBit s.val then decide (s=a)else true)=true:=by
   simpa only [safe,ce] using ok
  have one:=List.all_eq_true.mp h (q i) (List.mem_finRange _)
  have exactSeat:q i=a:=by simpa only [inMask,if_true,decide_eq_true_eq] using one
  intro z hz
  change z∈c.extend i p at hz
  simp only [extend,ce,List.mem_cons] at hz
  rcases hz with rfl|hprev
  · exact exactSeat
  · exact hp z hprev
def Atlas.exhaust(t:Atlas):Nat→Nat→List Pin→List CoverMask→Bool
 | 0,_,_,_=>false
 | n+1,k,p,v=>match t.node k with
  | .leaf b=>decide (b<t.masks.size) && (t.book b).all fun z=>
    (List.finRange 64).all fun s=>if permit p z.1 s && prior v z.1 s then z.2.testBit s.val else true
  | .split i es=>((List.finRange 64).all fun s=>if permit p i s && prior v i s then es.any (fun o=>o.mask.testBit s.val) else true) &&
     es.all (fun c=>c.safe && t.exhaust n c.row (c.extend i p) ((i,c.mask)::v))
theorem Atlas.reachesRealPrice(t:Atlas)(n k:Nat)(p:List Pin)(v:List CoverMask)(q:Board)
 (hp:holdsPins q p)(hv:holdsMasks q v)(h:t.exhaust n k p v=true):
 ∃b:Nat,b<t.masks.size ∧ holdsMasks q (t.book b):=by
 induction n generalizing k p v with
 | zero=>simp only [exhaust,Bool.false_eq_true] at h
 | succ n ih=>
  cases ee:t.node k with
  | leaf b=>
   simp only [exhaust,ee,Bool.and_eq_true,decide_eq_true_eq] at h
   refine ⟨b,h.1,?_⟩
   intro z hz
   have paid:=List.all_eq_true.mp (List.all_eq_true.mp h.2 z hz) (q z.1) (List.mem_finRange _)
   simpa only [permitted q p hp,seen q v hv,Bool.and_self,true_and,if_true] using paid
  | split i es=>
   simp only [exhaust,ee,Bool.and_eq_true] at h
   have width:=List.all_eq_true.mp h.1 (q i) (List.mem_finRange _)
   have inside:es.any (fun c=>c.mask.testBit (q i).val)=true:=by
    simpa only [permitted q p hp,seen q v hv,Bool.and_self,true_and,if_true] using width
   obtain ⟨c,hc,hm⟩:=List.any_eq_true.mp inside
   obtain ⟨safe,future⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 c hc)
   apply ih c.row (c.extend i p) ((i,c.mask)::v) (c.remains i q p hp safe hm) _ future
   intro z hz
   rcases List.mem_cons.mp hz with rfl|hz'
   · exact hm
   · exact hv z hz'
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage
def full : Nat := 2^64-1
def singleton (x:Cell) : Nat := 2^x.val
theorem finiteFull : ∀s:Cell,full.testBit s.val=true:=by decide +kernel
theorem singletonTruth : ∀x s:Cell,(singleton x).testBit s.val=decide (s=x):=by decide +kernel
def allowedByPin (i:Cell)(z:Pin):Nat:=if i=z.1 then singleton z.2 else full ^^^ singleton z.2
def pinSeats(i:Cell):List Pin→Nat
 | []=>full
 | z::zs=>allowedByPin i z &&& pinSeats i zs
theorem includesPins(q:Board)(i:Cell)(p:List Pin)(hp:holdsPins q p):(pinSeats i p).testBit (q i).val=true:=by
 induction p with
 | nil=>exact finiteFull _
 | cons z zs ih=>
  have h:q z.1=z.2:=hp z (List.mem_cons_self ..)
  have tail:=ih (fun w hw=>hp w (List.mem_cons_of_mem _ hw))
  rw [pinSeats,Nat.testBit_and,tail,Bool.and_true]
  by_cases e:i=z.1
  · simp [allowedByPin,e,singletonTruth,h]
  · have ne:q i≠z.2:=fun bad=>e (q.injective (bad.trans h.symm))
    simp [allowedByPin,e,Nat.testBit_xor,finiteFull,singletonTruth,ne]
def conditionSeats(i:Cell):List CoverMask→Nat
 | []=>full
 | z::zs=>if i=z.1 then z.2 &&& conditionSeats i zs else conditionSeats i zs
theorem includesConditions(q:Board)(i:Cell)(p:List CoverMask)(hp:holdsMasks q p):(conditionSeats i p).testBit (q i).val=true:=by
 induction p with
 | nil=>exact finiteFull _
 | cons z zs ih=>
  have h:=hp z (List.mem_cons_self ..)
  have tail:=ih (fun w hw=>hp w (List.mem_cons_of_mem _ hw))
  by_cases e:i=z.1
  · rw [conditionSeats,if_pos e,Nat.testBit_and,tail,Bool.and_true];simpa only [e] using h
  · simpa only [conditionSeats,if_neg e] using tail
def possible (p:List Pin)(v:List CoverMask)(i:Cell):Nat:=pinSeats i p &&& conditionSeats i v
theorem included(q:Board)(p:List Pin)(v:List CoverMask)(i:Cell)
 (hp:holdsPins q p)(hv:holdsMasks q v):(possible p v i).testBit (q i).val=true:=by
 simp only [possible,Nat.testBit_and,includesPins q i p hp,includesConditions q i v hv,Bool.and_self]
def contained (m n:Nat):Bool:=decide (m &&& n=m)
theorem inside {m n s:Nat} (h:contained m n=true)(v:m.testBit s=true):n.testBit s=true:=by
 have e:m &&& n=m:=of_decide_eq_true h
 have a:=congrArg (fun u:Nat=>u.testBit s) e
 simpa only [Nat.testBit_and,v,Bool.true_and] using a
def unionEdges:List Child→Nat
 | []=>0
 | c::cs=>c.mask ||| unionEdges cs
theorem chooseEdge (es:List Child)(s:Nat)(h:(unionEdges es).testBit s=true):
 ∃c∈es,c.mask.testBit s=true:=by
 induction es with
 | nil=>simp [unionEdges] at h
 | cons c cs ih=>
  rw [unionEdges,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with a|b
  · exact ⟨c,List.mem_cons_self ..,a⟩
  · obtain ⟨e,he,ed⟩:=ih b
    exact ⟨e,List.mem_cons_of_mem c he,ed⟩
def Child.uniquePin (c:Child):Bool:=match c.onlySeat with
 | none=>true
 | some a=>contained c.mask (singleton a)
theorem Child.truthful (c:Child)(h:c.uniquePin=true):c.safe=true:=by
 cases ce:c.onlySeat with
 | none=>simp only [safe,ce]
 | some a=>
  have u:contained c.mask (singleton a)=true:=by simpa only [uniquePin,ce] using h
  simpa only [safe,ce,List.all_eq_true] using
   (show ∀s∈List.finRange 64,(if c.mask.testBit s.val then decide (s=a)else true)=true from by
    intro s _
    by_cases has:c.mask.testBit s.val=true
    · simpa only [has,if_true,←singletonTruth] using inside u has
    · simp [has])
def Atlas.cover(t:Atlas):Nat→Nat→List Pin→List CoverMask→Bool
 | 0,_,_,_=>false
 | n+1,k,p,v=>match t.node k with
  | .leaf b=>decide (b<t.masks.size) && (t.book b).all (fun z=>contained (possible p v z.1) z.2)
  | .split i es=>contained (possible p v i) (unionEdges es) &&
    es.all (fun c=>c.uniquePin && t.cover n c.row (c.extend i p) ((i,c.mask)::v))
theorem Atlas.reachesOriginal (t:Atlas)(n k:Nat)(p:List Pin)(v:List CoverMask)(q:Board)
 (hp:holdsPins q p)(hv:holdsMasks q v)(h:t.cover n k p v=true):
 ∃b:Nat,b<t.masks.size ∧ holdsMasks q (t.book b):=by
 induction n generalizing k p v with
 | zero=>simp only [cover,Bool.false_eq_true] at h
 | succ n ih=>
  cases ee:t.node k with
  | leaf b=>
   simp only [cover,ee,Bool.and_eq_true,decide_eq_true_eq] at h
   exact ⟨b,h.1,fun z hz=>inside (List.all_eq_true.mp h.2 z hz) (included q p v z.1 hp hv)⟩
  | split i es=>
   simp only [cover,ee,Bool.and_eq_true] at h
   obtain ⟨c,hc,hm⟩:=chooseEdge es (q i).val (inside h.1 (included q p v i hp hv))
   obtain ⟨u,nxt⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 c hc)
   apply ih c.row (c.extend i p) ((i,c.mask)::v) (c.remains i q p hp (c.truthful u) hm) _ nxt
   intro z hz
   rcases List.mem_cons.mp hz with rfl|hs
   · exact hm
   · exact hv z hs
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage.FastPair48And23
def atlas:Atlas:=⟨#[.split 19 [⟨6556818844977987454,none,1⟩,⟨140737488355328,some 47,2⟩,⟨288230376151711744,some 58,3⟩,⟨2305843009213693952,some 61,7⟩],
.leaf 0,
.leaf 1,
.split 53 [⟨8826773794661072764,none,4⟩,⟨2,some 1,5⟩,⟨36028797018963968,some 55,6⟩],
.leaf 2,
.leaf 3,
.leaf 4,
.split 53 [⟨6809161161599090556,none,8⟩,⟨2,some 1,9⟩,⟨36028797018963968,some 55,10⟩],
.leaf 5,
.leaf 6,
.leaf 7],#[
[(11,8388608),(19,6556818844977987454),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(59,1)],
[(11,8388608),(19,140737488355328),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,8826773794661072764),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,2),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,36028797018963968),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,6809161161599090556),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,2),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,36028797018963968),(59,1)]]⟩
def base:List Pin:=[(59,0),(29,63),(47,7),(35,56),(23,48),(11,23)]
theorem checked:atlas.cover 3 0 base []=true:=by decide +kernel
theorem covers(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h36:q 35=56)(h24:q 23=48)(h12:q 11=23):∃b:Nat,b<atlas.masks.size ∧ holdsMasks q (atlas.book b):=by
 apply atlas.reachesOriginal 3 0 base [] q _ _ checked
 · intro z hz
   simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
   · exact h60
   · exact h30
   · exact h48
   · exact h36
   · exact h24
   · exact h12
 · intro z hz
   exact False.elim (List.not_mem_nil hz)
end OriginalBoard8.Coverage.FastPair48And23
end
section
namespace OriginalBoard8.Tariffs.Rooms
open Finset
def room(a b:Cell):Prop:=∀q:Board,q 59=0→q 29=63→q 47=7→q 35=56→q 23=a→q 11=b → original q≤550468
end OriginalBoard8.Tariffs.Rooms
end
section
namespace OriginalBoard8.Coverage
open Tariffs
def checksPhysical (ms:List CoverMask)(c:Sheet):Bool:=(List.finRange 64).all fun i=>
 let z:=conditionSeats i ms
 (if i∈c.frame.pinned then contained z (singleton (c.frame.pos i)) else true) &&
  contained z (c.allowedSeats[i.val]?.getD (2^64-1))
theorem earnsPhysical(q:Board)(ms:List CoverMask)(c:Sheet)(hit:holdsMasks q ms)
 (ok:checksPhysical ms c=true):c.frame.holds q ∧ ∀i,c.extra i (q i)=true:=by
 have one (i:Cell):=(List.all_eq_true.mp ok) i (List.mem_finRange _)
 constructor
 · intro i pin
   have h:=Bool.and_eq_true_iff.mp (one i)
   have b:contained (conditionSeats i ms) (singleton (c.frame.pos i))=true:=by simpa only [if_pos pin] using h.1
   exact of_decide_eq_true (by simpa only [singletonTruth] using inside b (includesConditions q i ms hit))
 · intro i
   have h:=Bool.and_eq_true_iff.mp (one i)
   exact inside h.2 (includesConditions q i ms hit)
theorem boundOfActualVisit(t:Atlas)(b:Nat)(q:Board)(c:Sheet)(hit:holdsMasks q (t.book b))
 (ok:checksPhysical (t.book b) c=true)
 (bound:c.frame.holds q → (∀i,c.extra i (q i)=true) → OriginalBoard8.original q≤550468):
 OriginalBoard8.original q≤550468:=by
 obtain ⟨f,h⟩:=earnsPhysical q (t.book b) c hit ok
 exact bound f h
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage
open Tariffs
abbrev trueFirstRegionScore (j:Nat):Prop:=∀q:Board,q 59=0 → q 29=63 → q 47=7 → q 35=56 →
 holdsMasks q (FastPair48And23.atlas.book j) → original q≤550468
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Tariffs.ActualNumberedPairScope
open Finset SharedBank
def finitePairs(p:PairPrices)(seats:Cell→List Cell)(rate:ℤ):Bool:=
 (seats p.a).all fun s=>(seats p.b).all fun t=>if s != t then
 decide (p.floor≤physicalPairBill rate p.offX p.offY p.wageA p.wageB s t) else true
def literalPair(p:PairPrices)(f:Frame)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell):Bool:=
 (decide (p.truth f d ∧ (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY)) && finitePairs p seats rate
theorem truePair(p:PairPrices)(f:Frame)(q:Board)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell)
 (held:f.holds q)(coverSeats:∀i,q i∈seats i)(ok:literalPair p f d rate seats=true):
 p.floor≤rate*physicalSquare d q+∑i,p.fee i (q i):=by
 obtain ⟨header,pairs⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨⟨cover,apart,df,dx,pinned,distinct,_,_⟩,sx,sy⟩:=of_decide_eq_true header
 have ex: q p.a ≠ q p.b:=fun h=>distinct (q.injective h)
 have row:=List.all_eq_true.mp pairs (q p.a) (coverSeats _)
 have bill:=List.all_eq_true.mp row (q p.b) (coverSeats _)
 have cost:p.floor≤physicalPairBill rate p.offX p.offY p.wageA p.wageB (q p.a) (q p.b):=by simpa [ex] using bill
 have ax:=pairPhysicalSum q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) x cover apart df dx (fun j hj=>held _ (pinned j hj))
 have ay:=pairPhysicalSum q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) y cover apart df dx (fun j hj=>held _ (pinned j hj))
 unfold physicalSquare
 rw [ax,ay,sx,sy]
 change _≤_+∑i,twoRowFee p.a p.b p.wageA p.wageB i (q i)
 rw [exactTwoRowPayroll]
 simpa [physicalPairBill,add_assoc] using cost
def physicalCheck(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell):Bool:=match t with
 | .two p=>literalPair p f d rate seats
 | other=>other.quickAccept f m d rate
theorem paid(t:Tariff)(f:Frame)(m:ℕ)(valid:f.matches m)(q:Board)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell)
 (nonneg:0≤rate)(held:f.holds q)(allowed:∀i,q i∈seats i)(ok:physicalCheck t f m d rate seats=true):
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i):=by
 cases t with
 | two p=>exact truePair _ _ _ _ _ _ held allowed ok
 | _ =>apply Tariff.everyFeeIsGenuine _ f q d rate nonneg held
       rw [Tariff.quickCorrect _ f m d rate valid]
       exact ok
end OriginalBoard8.Tariffs.ActualNumberedPairScope
end
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset SharedBank
def doublyScopedPage(c:Sheet)(m:Nat)(seats:Cell→List Cell)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k; ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) seats)
theorem actualBothBound(c:Sheet)(m:Nat)(seats:Cell→List Cell)(goal:ℤ)(q:Board)
    (all:∀j:Fin 8,doublyScopedPage c m seats j=true)
    (valid:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
    (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(board:∀i,q i∈seats i):original q≤4*goal:=by
 have core:c.scale*original q≤c.total:=by
   apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>s∈seats i ∧ c.allows i s=true) (fun i=>⟨board i,c.permitted q f h i⟩) c.row c.col c.low
   · intro i s ih
     let j:Fin 8:=⟨i.val/8,by omega⟩
     let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
     obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
     have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
     have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
     change survivingRow c m seats (tile j k)=true at ok
     rw [index] at ok
     have sm:=List.all_eq_true.mp ok s ih.1
     have allowed:c.quickAllow m i s=true:=(c.allowCorrect m valid i s).symm.trans ih.2
     rw [c.trueSalary i s men]
     simpa [allowed] using sm
   · intro d hd
     obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
     let j:Fin 8:=⟨(d-1)/4,by omega⟩
     let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
     obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
     have paid:=List.all_eq_true.mp bills k (List.mem_finRange k)
     have index:divisor j k=d:=by dsimp [divisor,j,k];omega
     dsimp only at paid
     rw [index] at paid
     have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
     have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
     have nonnegative:0≤c.rate d:=by rw [rate];positivity
     have b:=ActualNumberedPairScope.paid (c.purse d) c.frame m valid q d (c.rate d) seats nonnegative f board paid
     change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
     rw [←mul_assoc,←rate]
     exact b
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt core low)
 have four:original q=4*OriginalGridArithmetic.original q:=OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end OriginalBoard8.Tariffs.Invoices
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant
open Finset
theorem foldBound (b d:ℤ)(l:List ℤ)(v:ℤ)(start:b≤d*v)(other:∀x∈l,b≤d*x):
 b≤d*l.foldl min v:=by
 induction l generalizing v with
 | nil => exact start
 | cons a t ih =>
   change b≤d*t.foldl min (min v a)
   apply ih
   · rcases le_total v a with h|h
     · simpa [min_eq_left h] using start
     · simpa [min_eq_right h] using other a (by simp)
   · exact fun x hx=>other x (List.mem_cons_of_mem _ hx)
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤7*j,p j z≤d*large)
 (arc:∀j<n,∀z≤7*j,∀c:Fin 8,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤7*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<7*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 8).map (proposed rows large j old z)
   have lower:p (j+1) z≤d*vals.foldl min large:=by
     apply foldBound _ _ _ _ (infinity _ hj _ hz)
     intro t ht
     obtain ⟨c,_,rfl⟩:=List.mem_map.mp ht
     dsimp only [proposed]
     split
     next cond =>
       obtain ⟨left,small⟩:=cond
       have rest:=ih (by omega) (z-c.val) small
       have one:=arc j (by omega) (z-c.val) small c
       rw [Nat.sub_add_cancel left] at one
       dsimp only [old]
       rw [mul_add]
       linarith
     next no => exact infinity _ hj _ hz
   simpa [vals,old,look,compute,next,h] using lower
theorem ordinaryFinalCheckOfPotentials (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(rate shift floor:ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤7*j,p j z≤d*large)
 (arc:∀j<n,∀z≤7*j,∀c:Fin 8,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤7*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤7*n:=by have:=List.mem_range.mp hz;omega
 have h:=computeDominates rows large d n p pos origin infinity arc n (by omega) z bound
 have t:=last z bound
 apply decide_eq_true
 by_contra! deny
 have neg:=mul_lt_mul_of_pos_left deny pos
 rw [mul_add] at neg
 linarith
/-- Each row gives eight one-dimensional inequalities. There is no arc-by-arc recomputation
when a single slope lies below all actual numbered salaries. -/
def affine (a:ℤ)(g:Array ℤ)(j z:ℕ):ℤ:=a*(z:ℤ)+∑i∈range j,look g i
theorem affineArc (a d:ℤ)(g:Array ℤ)(n:ℕ)(rows:Table)
 (per:∀j<n,∀c:Fin 8,look g j+a*(c.val:ℤ)≤d*get rows j c.val):
 ∀j<n,∀z≤7*j,∀c:Fin 8,affine a g (j+1) (z+c.val)≤affine a g j z+d*get rows j c.val:=by
 intro j hj z _ c
 have h:=per j hj c
 simp only [affine,Finset.sum_range_succ,Nat.cast_add,mul_add]
 linarith
end RealPhysicalAxis8.SelfPaid.RationalMinorant
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
def back (m s k : ℕ) := (s+(m-k%m))%m
theorem back_step (m r k : ℕ) (hm : 0 < m) (hr : r < m) : back m ((r+k)%m) k=r:=by
 unfold back
 calc
  _ = (r+k+(m-k%m))%m := Nat.mod_add_mod _ _ _
  _ = (r+(m-k%m)+k)%m := by congr 1; omega
  _ = (r+(m-k%m)+k%m)%m := (Nat.add_mod_mod _ _ _).symm
  _ = r := by
   have h:=Nat.mod_lt k hm
   rw [show r+(m-k%m)+k%m=r+m by omega]
   simp [Nat.mod_eq_of_lt hr]
def prop (rows:Table)(j m:ℕ)(d a:ℤ)(previous:Array ℤ)(s:ℕ)(k:Fin 8):ℤ :=
 look previous (back m s k.val)+d*get rows j k.val-a*(k.val:ℤ)
def generate (rows:Table)(m:ℕ)(d a cap:ℤ):ℕ→Array ℤ
 | 0 => Array.ofFn fun r:Fin m=> if r.val=0 then (0:ℤ) else cap
 | j+1 => let old:=generate rows m d a cap j
          Array.ofFn fun s:Fin m=>((List.finRange 8).map (prop rows j m d a old s.val)).foldl min cap
theorem zeroPrice (rows:Table)(m:ℕ)(d a cap:ℤ)(hm : 0 < m):
 look (generate rows m d a cap 0) 0=0:=by simp [generate,look,hm]
theorem priceCap (rows:Table)(m j r:ℕ)(d a cap:ℤ)(hr : r < m)(ht:0≤cap):
 look (generate rows m d a cap j) r≤cap:=by
 cases j with
 | zero=>simp [generate,look,hr];split<;>omega
 | succ j=>
   have h:=foldMinStart ((List.finRange 8).map (prop rows j m d a (generate rows m d a cap j) r)) cap
   simpa [generate,look,hr] using h
theorem liftArc (rows:Table)(m j r:ℕ)(d a cap:ℤ)(hm : 0 < m)(hr : r < m)(k:Fin 8):
 look (generate rows m d a cap (j+1)) ((r+k.val)%m)+a*(k.val:ℤ)≤
 look (generate rows m d a cap j) r+d*get rows j k.val:=by
 let old:=generate rows m d a cap j
 let s:=(r+k.val)%m
 have hs : s < m:=Nat.mod_lt _ hm
 let f:=prop rows j m d a old s
 have mem:f k∈(List.finRange 8).map f:= List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
 have cmp:=foldMinMember _ cap _ mem
 have val:f k=look old r+d*get rows j k.val-a*(k.val:ℤ):=by simp [f,prop,s,back_step m r k.val hm hr]
 rw [val] at cmp
 have key:look (generate rows m d a cap (j+1)) s≤look old r+d*get rows j k.val-a*(k.val:ℤ):=by
   simpa [generate,look,hs,old,f] using cmp
 dsimp only [s,old] at key
 linarith only [key]
end RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
def pot (rows:Table)(m:ℕ)(d a cap:ℤ)(j z:ℕ):ℤ :=
 a*(z:ℤ)+look (generate rows m d a cap j) (z%m)
theorem sufficient (rows:Table)(n m:ℕ)(d a cap rate shift floor large:ℤ)
 (hm : 0 < m)(hd:0<d)(ht:0≤cap)
 (hcap:cap+max 0 (a*((7*n:ℕ):ℤ))≤d*large)
 (terminal:∀z:Fin (7*n+1),d*floor≤d*tax rate shift z.val+pot rows m d a cap n z.val):
 finalCheck n rate shift floor large rows=true:=by
 apply ordinaryFinalCheckOfPotentials rows large d n (pot rows m d a cap) rate shift floor hd
 · simp [pot,zeroPrice rows m d a cap hm]
 · intro j hj z hz
   have h:=priceCap rows m j (z%m) d a cap (Nat.mod_lt _ hm) ht
   have hn:z≤7*n:=by omega
   have b:a*(z:ℤ) ≤ max 0 (a*((7*n:ℕ):ℤ)):=by
    by_cases ha:0≤a
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (by positivity)) (le_max_left _ _)
   unfold pot
   linarith only [h,b,hcap]
 · intro j _ z _ k
   have h:=liftArc rows m j (z%m) d a cap hm (Nat.mod_lt _ hm) k
   rw [Nat.mod_add_mod] at h
   simp only [pot,Nat.cast_add,mul_add]
   linarith only [h]
 · intro z hz; exact terminal ⟨z,by omega⟩
end RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
end
section
namespace OriginalBoard8.Tariffs.ActualAxisWheels
open Finset RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
structure Wheel where
 period : ℕ
 denom : ℤ
 slope : ℤ
def mayPay(w:Wheel)(p:AxisPrices)(rate:ℤ):Bool:=
 let n:=p.p.unpinned.size
 decide (0 < w.period ∧ 0 < w.denom ∧ (2^20:ℤ)+max 0 (w.slope*((7*n:ℕ):ℤ))≤w.denom*p.large ∧
  ∀z:Fin (7*n+1),w.denom*p.floor≤w.denom*RealPhysicalAxis8.tax rate p.shift z.val+
   pot p.rows w.period w.denom w.slope (2^20) n z.val)
theorem trueFloor(w:Wheel)(p:AxisPrices)(rate:ℤ)(h:mayPay w p rate=true):
 RealPhysicalAxis8.SelfPaid.finalCheck p.p.unpinned.size rate p.shift p.floor p.large p.rows=true:=by
 obtain ⟨m,d,c,z⟩:=of_decide_eq_true h
 exact sufficient _ _ _ _ _ _ _ _ _ _ m d (by decide) c z
def shiftPaid(p:AxisPrices)(f:Frame):Prop:=
 (∑j∈range p.p.pinned.size,SharedBank.signed p.a (f.pos (p.p.frozen j)))-7*(p.p.unpinned.size:ℤ)=p.shift
instance(p:AxisPrices)(f:Frame):Decidable (shiftPaid p f):=by unfold shiftPaid;infer_instance
def twoWheels (t:Tariff)(f:Frame)(d:ℕ)(rate:ℤ)(u v:Wheel):Bool:=
 match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ shiftPaid x f ∧ mayPay u x rate=true ∧ y.p.truth f d ∧ shiftPaid y f ∧ mayPay v y rate=true)
 | _=>false
theorem twoWheelsPay(t:Tariff)(f:Frame)(d m:ℕ)(rate:ℤ)(u v:Wheel)(h:twoWheels t f d rate u v=true):
 t.quickAccept f m d rate=true:=by
 cases t with
 | axes x y =>
   obtain ⟨a,b,c,ex,hx,cy,ey,hy⟩:=of_decide_eq_true h
   apply decide_eq_true
   exact ⟨a,b,c,⟨ex,trueFloor _ _ _ hx⟩,cy,⟨ey,trueFloor _ _ _ hy⟩⟩
 | _ => contradiction
end OriginalBoard8.Tariffs.ActualAxisWheels
end
section
namespace OriginalBoard8.Tariffs.Invoices.WheelPages
open ActualAxisWheels
abbrev Codes:=List (ℕ×(Wheel×Wheel))
def fast(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell)(codes:Codes):Bool:=
 match codes.lookup d with
 | none=>ActualNumberedPairScope.physicalCheck t f m d rate seats
 | some (a,b)=> twoWheels t f d rate a b
theorem sound(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell)(codes:Codes)
 (h:fast t f m d rate seats codes=true):ActualNumberedPairScope.physicalCheck t f m d rate seats=true:=by
 cases e:codes.lookup d with
 | none=>simpa [fast,e] using h
 | some ab=>
  have p:twoWheels t f d rate ab.1 ab.2=true:=by simpa [fast,e] using h
  cases t with
  | axes u v=>exact twoWheelsPay (.axes u v) f d m rate ab.1 ab.2 p
  | _=>contradiction
def verify(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(j:Fin 8)(codes:Codes):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;fast (c.purse d) c.frame m d (c.rate d) seats codes)
theorem genuinePage(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(j:Fin 8)(codes:Codes)
 (h:verify c m seats j codes=true) : doublyScopedPage c m seats j=true:=by
 obtain ⟨rows,bills⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 refine ⟨rows,List.all_eq_true.mpr ?_⟩
 intro k hk
 exact sound _ _ _ _ _ _ _ (List.all_eq_true.mp bills k hk)
end OriginalBoard8.Tariffs.Invoices.WheelPages
end
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset
def allOriginalSeats(c:Sheet)(m:Nat)(i:Cell):List Cell :=
 (List.finRange 64).filter (c.quickAllow m i)
theorem actuallyPermitted(c:Sheet)(m:Nat)(valid:c.frame.matches m)(q:Board)
 (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(i:Cell):q i∈allOriginalSeats c m i := by
   apply List.mem_filter.mpr
   exact ⟨List.mem_finRange _,(c.allowCorrect m valid i _).symm.trans (c.permitted q f h i)⟩
end OriginalBoard8.Tariffs.Invoices
end
end OriginalDelacorteEightLiteral24At48
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
open SharedBank Invoices ActualAxisWheels
def ownerFrame (p:Donors) : Frame := ⟨p.pinned.toList.toFinset,#[]⟩
theorem sameOwners(p:Donors)(d:ℕ)(f:Frame)(valid:p.truth (ownerFrame p) d)
 (included:∀j∈range p.pinned.size,p.frozen j∈f.pinned) : p.truth f d := by
 obtain ⟨a,b,c,e,_,t⟩:=valid
 exact ⟨a,b,c,e,included,t⟩
def numericalOnly (v:AxisPrices)(f:Frame)(r:ℤ)(w:Option Wheel):Bool:=
 match w with
 | none => decide (v.numerics f r)
 | some u => decide (shiftPaid v f) && mayPay u v r
theorem numericalTrue (v:AxisPrices)(f:Frame)(r:ℤ)(w:Option Wheel)
 (h:numericalOnly v f r w=true):v.numerics f r:=by
 cases w with
 | none=>exact of_decide_eq_true h
 | some u=>
   obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
   exact ⟨of_decide_eq_true a, trueFloor _ _ _ b⟩
theorem originalOwnerBank (x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(s:Cell→List Cell)
 (u v:Option Wheel)(dx:x.a=false)(dy:y.a=true)(same:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d)
 (included:∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned)
 (nx:numericalOnly x f r u=true)(ny:numericalOnly y f r v=true):
 ActualNumberedPairScope.physicalCheck (.axes x y) f m d r s=true:=by
 have one:=sameOwners x.p d f original included
 have two:y.p.truth f d:=same.symm ▸ one
 exact decide_eq_true ⟨dx,dy,one,numericalTrue _ _ _ _ nx,two,numericalTrue _ _ _ _ ny⟩
theorem physicalPageFromRealRowsAndFourDivisors(c:Sheet)(m:ℕ)(s:Cell→List Cell)(j:Fin 8)
 (rows:∀k:Fin 8,survivingRow c m s (tile j k)=true)
 (banks:∀k:Fin 4, let d:=divisor j k; ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) s=true):
 doublyScopedPage c m s j=true := by
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun k _=>rows k),List.all_eq_true.mpr (fun k _=>banks k)⟩
theorem allSixtyFourBitsAreOn : ∀s:Cell, (2^64-1:ℕ).testBit s.val=true := by decide +kernel
theorem noPhysicalSeatExclusion(c:Sheet)(i:Cell)(full:c.allowedSeats[i.val]?.getD (2^64-1)=2^64-1)(s:Cell):c.extra i s=true:=by
 unfold Sheet.extra
 rw [full]
 exact allSixtyFourBitsAreOn s
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
open FastPhysicalAxes Invoices ActualAxisWheels SharedBank
structure PaidFamily where
 divisorNumber : ℕ
 tariff : Tariff
 bill : Frame → ℕ → ℤ → (Cell → List Cell) → Bool
 sound : ∀ f m r seats, bill f m r seats=true →
  ActualNumberedPairScope.physicalCheck tariff f m divisorNumber r seats=true

def ordinary (d:ℕ)(t:Tariff) : PaidFamily :=
 ⟨d,t,fun f m r s=>ActualNumberedPairScope.physicalCheck t f m d r s,fun _ _ _ _ h=>h⟩

def axes (d:ℕ)(x y:AxisPrices)(u v:Option Wheel)(dx:x.a=false)(dy:y.a=true)(both:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d) : PaidFamily where
 divisorNumber := d
 tariff := .axes x y
 bill := fun f _ r _ => (decide (∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned) &&
   numericalOnly x f r u) && numericalOnly y f r v
 sound := by
  intro f m r seats h
  obtain ⟨part,right⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨cover,left⟩:=Bool.and_eq_true_iff.mp part
  exact originalOwnerBank x y f m d r seats u v dx dy both original (of_decide_eq_true cover) left right

def get (b:Array PaidFamily)(d:ℕ) : PaidFamily := b[d]?.getD (ordinary d .parity)
def verify(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(b:Array PaidFamily)(j:Fin 8):Bool :=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;let e:=get b d;
   decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) seats)
theorem genuine(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(b:Array PaidFamily)(j:Fin 8)
 (same:∀k:Fin 4,c.purse (divisor j k)=(get b (divisor j k)).tariff)
 (h:verify c m seats b j=true) : doublyScopedPage c m seats j=true := by
 obtain ⟨rows,nums⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 refine ⟨rows,List.all_eq_true.mpr ?_⟩
 intro k hk
 let d:=divisor j k
 let e:=get b d
 have both:(decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) seats)=true :=
  List.all_eq_true.mp nums k hk
 obtain ⟨id,paid⟩:=Bool.and_eq_true_iff.mp both
 have dd:e.divisorNumber=d:=of_decide_eq_true id
 have result:=e.sound c.frame m (c.rate d) seats paid
 rw [dd] at result
 change ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) seats=true
 rw [same k]
 exact result
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
def owner2:Donors:=⟨#[1,3,5,7,9,15,17,19,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[11,13,23,29,35,39,41,47,55,59],#[22,0,22,1,22,2,22,3,22,4,22,22,22,22,22,5,22,6,22,7,22,8,22,22,22,9,22,10,22,22,22,11,22,12,22,22,22,13,22,22,22,22,22,14,22,15,22,22,22,16,22,17,22,18,22,22,22,19,22,22,22,20,22,21]⟩
def owner4:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,53,56,62],#[11,23,29,35,41,47,59],#[14,14,0,14,14,1,14,14,2,14,14,14,14,14,3,14,14,4,14,14,5,14,14,14,14,14,6,14,14,14,14,14,7,14,14,14,14,14,8,14,14,14,14,14,9,14,14,14,14,14,10,14,14,11,14,14,12,14,14,14,14,14,13,14]⟩
def owner6:Donors:=⟨#[2,5,8,14,17,20,26,32,38,50,53,56,62],#[11,23,29,35,41,44,47,59],#[13,13,0,13,13,1,13,13,2,13,13,13,13,13,3,13,13,4,13,13,5,13,13,13,13,13,6,13,13,13,13,13,7,13,13,13,13,13,8,13,13,13,13,13,13,13,13,13,13,13,9,13,13,10,13,13,11,13,13,13,13,13,12,13]⟩
def owner10:Donors:=⟨#[3,15,27,31,43,51,63],#[7,11,19,23,35,39,47,55,59],#[7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,7,2,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def owner12:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def owner14:Donors:=⟨#[3,7,15,19,27,31,43,51,55,63],#[11,23,35,39,47,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,10,10,10,10,6,10,10,10,10,10,10,10,7,10,10,10,8,10,10,10,10,10,10,10,9]⟩
def owner15:Donors:=⟨#[3,7,15,19,27,31,43,51,63],#[11,23,35,39,47,55,59],#[9,9,9,0,9,9,9,1,9,9,9,9,9,9,9,2,9,9,9,3,9,9,9,9,9,9,9,4,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8]⟩
def owner17:Donors:=⟨#[3,7,15,27,31,43,51,63],#[11,19,23,35,39,47,55,59],#[8,8,8,0,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,8,8,8,3,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner19:Donors:=⟨#[4,14,19,24,34,44,49,54],#[9,29,39,59],#[8,8,8,8,0,8,8,8,8,8,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner20:Donors:=⟨#[4,14,19,24,34,49,54],#[9,29,39,44,59],#[7,7,7,7,0,7,7,7,7,7,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner22:Donors:=⟨#[4,14,19,24,44,49,54],#[9,29,34,39,59],#[7,7,7,7,0,7,7,7,7,7,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner23:Donors:=⟨#[4,9,14,19,24,34,39,44,49,54],#[29,59],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,3,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,8,10,10,10,10,9,10,10,10,10,10,10,10,10,10]⟩
def owner25:Donors:=⟨#[4,9,14,19,24,34,44,49,54],#[29,39,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner27:Donors:=⟨#[4,9,14,19,24,34,49,54],#[29,39,44,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner29:Donors:=⟨#[4,9,14,19,24,44,49,54],#[29,34,39,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner30:Donors:=⟨#[4,9,14,19,24,49,54],#[29,34,39,44,59],#[7,7,7,7,0,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner32:Donors:=⟨#[4,9,14,24,44,49,54],#[19,29,34,39,59],#[7,7,7,7,0,7,7,7,7,1,7,7,7,7,2,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner34:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def owner39:Donors:=⟨#[6,20,27,34,48,62],#[13,41,55],#[6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner40:Donors:=⟨#[6,20,27,48,62],#[13,34,41,55],#[5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5]⟩
def owner41:Donors:=⟨#[15,31,63],#[7,23,39,47,55],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner43:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def owner44:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def owner45:Donors:=⟨#[7,15,31,55,63],#[23,39,47],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,4]⟩
def owner46:Donors:=⟨#[7,15,31,63],#[23,39,47,55],#[4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]⟩
def owner48:Donors:=⟨#[17,26,44,53,62],#[8,35],#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,4,5]⟩
def owner50:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def owner51:Donors:=⟨#[8,17,26,53,62],#[35,44],#[5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,4,5]⟩
def owner56:Donors:=⟨#[19,49],#[9,29,39,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner57:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner58:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner61:Donors:=⟨#[9,49],#[19,29,39,59],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner62:Donors:=⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def owner63:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner64:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def owner66:Donors:=⟨#[27,55],#[13,41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def owner67:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner68:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner70:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner71:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def owner72:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def owner73:Donors:=⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner74:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def owner75:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner76:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner77:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner78:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner79:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def owner80:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def owner81:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def owner82:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def owner83:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
theorem covers2 : owner2.truth (ownerFrame owner2) 2 := by decide +kernel
theorem covers4 : owner4.truth (ownerFrame owner4) 3 := by decide +kernel
theorem covers6 : owner6.truth (ownerFrame owner6) 3 := by decide +kernel
theorem covers10 : owner10.truth (ownerFrame owner10) 4 := by decide +kernel
theorem covers12 : owner12.truth (ownerFrame owner12) 4 := by decide +kernel
theorem covers14 : owner14.truth (ownerFrame owner14) 4 := by decide +kernel
theorem covers15 : owner15.truth (ownerFrame owner15) 4 := by decide +kernel
theorem covers17 : owner17.truth (ownerFrame owner17) 4 := by decide +kernel
theorem covers19 : owner19.truth (ownerFrame owner19) 5 := by decide +kernel
theorem covers20 : owner20.truth (ownerFrame owner20) 5 := by decide +kernel
theorem covers22 : owner22.truth (ownerFrame owner22) 5 := by decide +kernel
theorem covers23 : owner23.truth (ownerFrame owner23) 5 := by decide +kernel
theorem covers25 : owner25.truth (ownerFrame owner25) 5 := by decide +kernel
theorem covers27 : owner27.truth (ownerFrame owner27) 5 := by decide +kernel
theorem covers29 : owner29.truth (ownerFrame owner29) 5 := by decide +kernel
theorem covers30 : owner30.truth (ownerFrame owner30) 5 := by decide +kernel
theorem covers32 : owner32.truth (ownerFrame owner32) 5 := by decide +kernel
theorem covers34 : owner34.truth (ownerFrame owner34) 6 := by decide +kernel
theorem covers39 : owner39.truth (ownerFrame owner39) 7 := by decide +kernel
theorem covers40 : owner40.truth (ownerFrame owner40) 7 := by decide +kernel
theorem covers41 : owner41.truth (ownerFrame owner41) 8 := by decide +kernel
theorem covers43 : owner43.truth (ownerFrame owner43) 8 := by decide +kernel
theorem covers44 : owner44.truth (ownerFrame owner44) 8 := by decide +kernel
theorem covers45 : owner45.truth (ownerFrame owner45) 8 := by decide +kernel
theorem covers46 : owner46.truth (ownerFrame owner46) 8 := by decide +kernel
theorem covers48 : owner48.truth (ownerFrame owner48) 9 := by decide +kernel
theorem covers50 : owner50.truth (ownerFrame owner50) 9 := by decide +kernel
theorem covers51 : owner51.truth (ownerFrame owner51) 9 := by decide +kernel
theorem covers56 : owner56.truth (ownerFrame owner56) 10 := by decide +kernel
theorem covers57 : owner57.truth (ownerFrame owner57) 10 := by decide +kernel
theorem covers58 : owner58.truth (ownerFrame owner58) 10 := by decide +kernel
theorem covers61 : owner61.truth (ownerFrame owner61) 10 := by decide +kernel
theorem covers62 : owner62.truth (ownerFrame owner62) 11 := by decide +kernel
theorem covers63 : owner63.truth (ownerFrame owner63) 13 := by decide +kernel
theorem covers64 : owner64.truth (ownerFrame owner64) 14 := by decide +kernel
theorem covers66 : owner66.truth (ownerFrame owner66) 14 := by decide +kernel
theorem covers67 : owner67.truth (ownerFrame owner67) 15 := by decide +kernel
theorem covers68 : owner68.truth (ownerFrame owner68) 16 := by decide +kernel
theorem covers70 : owner70.truth (ownerFrame owner70) 17 := by decide +kernel
theorem covers71 : owner71.truth (ownerFrame owner71) 18 := by decide +kernel
theorem covers72 : owner72.truth (ownerFrame owner72) 19 := by decide +kernel
theorem covers73 : owner73.truth (ownerFrame owner73) 20 := by decide +kernel
theorem covers74 : owner74.truth (ownerFrame owner74) 21 := by decide +kernel
theorem covers75 : owner75.truth (ownerFrame owner75) 22 := by decide +kernel
theorem covers76 : owner76.truth (ownerFrame owner76) 23 := by decide +kernel
theorem covers77 : owner77.truth (ownerFrame owner77) 25 := by decide +kernel
theorem covers78 : owner78.truth (ownerFrame owner78) 26 := by decide +kernel
theorem covers79 : owner79.truth (ownerFrame owner79) 27 := by decide +kernel
theorem covers80 : owner80.truth (ownerFrame owner80) 28 := by decide +kernel
theorem covers81 : owner81.truth (ownerFrame owner81) 29 := by decide +kernel
theorem covers82 : owner82.truth (ownerFrame owner82) 31 := by decide +kernel
theorem covers83 : owner83.truth (ownerFrame owner83) 32 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
theorem originalTariffAt (c:Sheet)(bb:Array PaidFamily)
 (data:c.banks=bb.map PaidFamily.tariff)(d:ℕ) : c.purse d=(get bb d).tariff:=by
 unfold Sheet.purse get
 rw [data, Array.getElem?_map]
 cases bb[d]? <;> rfl
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ChairTemplates
open Finset Invoices ActualAxisWheels SharedBank
/-- The mask on a fixed label is immaterial: only the pinned chair survives; on other
labels the raw mask and the common free mask completely determine the seat list. -/
def key (c:Sheet) (i:Cell) : Sum Cell ℕ :=
 if i∈c.frame.pinned then .inl (c.frame.pos i) else .inr (c.allowedSeats[i.val]?.getD (2^64-1))
def allowed (k:Sum Cell ℕ) (m:ℕ) (s:Cell) : Bool :=
 match k with | .inl t=>decide (s=t) | .inr a=>mb m s && a.testBit s.val
theorem trueChairTest (c:Sheet)(m:ℕ)(i s:Cell) :
 allowed (key c i) m s=c.quickAllow m i s := by
 by_cases h:i∈c.frame.pinned <;> simp [key,allowed,Sheet.quickAllow,Sheet.extra,h]
def decoded(k:Sum Cell ℕ)(m:ℕ):List Cell:=(List.finRange 64).filter (allowed k m)
theorem allForKey(c:Sheet)(m:ℕ)(i:Cell):decoded (key c i) m=allOriginalSeats c m i := by
 have eq:allowed (key c i) m=c.quickAllow m i:=funext (trueChairTest c m i)
 simp only [decoded,allOriginalSeats,eq]
/-- The index for each printed label need only refer to an authentic, fully decoded
room type, not to an additional table of sixty-four enumerated physical seats. -/
theorem fibreLookup {n:ℕ}(c:Sheet)(m:ℕ)(types:Fin n→Sum Cell ℕ)(menus:Fin n→List Cell)
 (address:Cell→Fin n)(seats:Cell→List Cell)
 (keyOf:∀i,key c i=types (address i))(menuOf:∀j,menus j=decoded (types j) m)
 (lookup:∀i,seats i=menus (address i)) (i:Cell):seats i=allOriginalSeats c m i:=by
 rw [lookup,menuOf,←keyOf,allForKey]

def payEveryListedChair(c:Sheet)(ss:Cell→List Cell)(i:Cell):Bool:=
 (ss i).all fun s=>decide (c.salary i s≤c.row i+c.col s)
theorem surviving(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(i:Cell)(h:payEveryListedChair c ss i=true):
 survivingRow c m ss i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have a:=List.all_eq_true.mp h s hs
 by_cases b:c.quickAllow m i s=true
 · simpa only [b,if_true] using a
 · exact if_neg b
def page(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(b:Array BoundBooks.PaidFamily)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>payEveryListedChair c ss (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;let e:=BoundBooks.get b d;
   decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) ss)
theorem full(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(b:Array BoundBooks.PaidFamily)(j:Fin 8)
 (h:page c m ss b j=true):BoundBooks.verify c m ss b j=true:=by
 obtain ⟨rows,rest⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun k hk=>surviving c m ss (tile j k) (List.all_eq_true.mp rows k hk)),rest⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ChairTemplates

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.MaskCensus
open Finset Invoices ActualAxisWheels ChairTemplates
def physicalMask (k:Sum Cell ℕ) (m:ℕ) : ℕ := match k with
 | .inl t => 2^t.val
 | .inr a => m &&& a
theorem singleChair : ∀ t s:Cell, (2^t.val : ℕ).testBit s.val=decide (s=t) := by decide +kernel
theorem decodesRealChair (c:Sheet)(m:ℕ)(i s:Cell) :
 (physicalMask (key c i) m).testBit s.val=c.quickAllow m i s := by
 rw [←trueChairTest]
 cases k:key c i with
 | inl t=>exact singleChair t s
 | inr a=>simp [physicalMask,allowed,mb,Nat.testBit_and]
def listed (m:ℕ):List Cell:=(List.finRange 64).filter (fun s=>m.testBit s.val)
structure Menu where
 mask:ℕ
 seats:List Cell
 checked:seats=listed mask
def zero:Menu:=⟨0,[],by decide +kernel⟩
def atLabel (a:Array Menu)(i:Cell):Menu:=a[i.val]?.getD zero
theorem physicalList (c:Sheet)(m:ℕ)(i:Cell)(a:Menu)(h:a.mask=physicalMask (key c i) m):
 a.seats=allOriginalSeats c m i := by
 rw [a.checked,h]
 have e:(fun s : Cell=>(physicalMask (key c i) m).testBit s.val)=c.quickAllow m i := funext (decodesRealChair c m i)
 simp only [listed,allOriginalSeats,e]
theorem wholeTable(c:Sheet)(m:ℕ)(a:Array Menu)(h:∀i:Cell,(atLabel a i).mask=physicalMask (key c i) m)
 (i:Cell):(atLabel a i).seats=allOriginalSeats c m i:=physicalList c m i (atLabel a i) (h i)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.MaskCensus

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m1:MaskCensus.Menu:=⟨2147483648,[31],by decide +kernel⟩
def m2:MaskCensus.Menu:=⟨140737488355328,[47],by decide +kernel⟩
def m4:MaskCensus.Menu:=⟨281474976710656,[48],by decide +kernel⟩
def m5:MaskCensus.Menu:=⟨9223372036854775808,[63],by decide +kernel⟩
def m6:MaskCensus.Menu:=⟨4294967296,[32],by decide +kernel⟩
def m7:MaskCensus.Menu:=⟨72057594037927936,[56],by decide +kernel⟩
def m8:MaskCensus.Menu:=⟨36028797018963968,[55],by decide +kernel⟩
def m9:MaskCensus.Menu:=⟨256,[8],by decide +kernel⟩
def m10:MaskCensus.Menu:=⟨128,[7],by decide +kernel⟩
def m12:MaskCensus.Menu:=⟨1,[0],by decide +kernel⟩
def m14:MaskCensus.Menu:=⟨16,[4],by decide +kernel⟩
def m16:MaskCensus.Menu:=⟨8,[3],by decide +kernel⟩
def m46:MaskCensus.Menu:=⟨144115188075855872,[57],by decide +kernel⟩
def m53:MaskCensus.Menu:=⟨288230376151711744,[58],by decide +kernel⟩
def m55:MaskCensus.Menu:=⟨1099511627776,[40],by decide +kernel⟩
def m62:MaskCensus.Menu:=⟨16777216,[24],by decide +kernel⟩
def m69:MaskCensus.Menu:=⟨4194304,[22],by decide +kernel⟩
def m87:MaskCensus.Menu:=⟨4611686018427387904,[62],by decide +kernel⟩
def m89:MaskCensus.Menu:=⟨32768,[15],by decide +kernel⟩
def m111:MaskCensus.Menu:=⟨4539206211924360822,[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m112:MaskCensus.Menu:=⟨4539206211924361078,[1,2,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m113:MaskCensus.Menu:=⟨4539206211924393846,[1,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m114:MaskCensus.Menu:=⟨4539206211924393838,[1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m115:MaskCensus.Menu:=⟨3098054329018317950,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,61],by decide +kernel⟩
def m116:MaskCensus.Menu:=⟨1152921504606846976,[60],by decide +kernel⟩
def m117:MaskCensus.Menu:=⟨512,[9],by decide +kernel⟩
def m118:MaskCensus.Menu:=⟨4250975833625164926,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m119:MaskCensus.Menu:=⟨4250975831477673086,[1,2,3,4,5,6,10,11,12,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m120:MaskCensus.Menu:=⟨8192,[13],by decide +kernel⟩
def m121:MaskCensus.Menu:=⟨4250975831477680254,[1,2,3,4,5,6,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m122:MaskCensus.Menu:=⟨1024,[10],by decide +kernel⟩
def m123:MaskCensus.Menu:=⟨4250975831477550206,[1,2,3,4,5,6,10,11,12,13,14,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m124:MaskCensus.Menu:=⟨131072,[17],by decide +kernel⟩
def m125:MaskCensus.Menu:=⟨4250975831477679230,[1,2,3,4,5,6,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m126:MaskCensus.Menu:=⟨2048,[11],by decide +kernel⟩
def m127:MaskCensus.Menu:=⟨4250975831477677182,[1,2,3,4,5,6,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m128:MaskCensus.Menu:=⟨4096,[12],by decide +kernel⟩
def m129:MaskCensus.Menu:=⟨4250975831477681278,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m130:MaskCensus.Menu:=⟨4250975831477534846,[1,2,3,4,5,6,14,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m131:MaskCensus.Menu:=⟨4250975835755863166,[1,2,3,4,5,6,10,11,12,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m132:MaskCensus.Menu:=⟨4250975835755870334,[1,2,3,4,5,6,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m133:MaskCensus.Menu:=⟨4250975835755740286,[1,2,3,4,5,6,10,11,12,13,14,16,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m134:MaskCensus.Menu:=⟨4250975835755867262,[1,2,3,4,5,6,10,11,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m135:MaskCensus.Menu:=⟨4250973636732615806,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m136:MaskCensus.Menu:=⟨2199023255552,[41],by decide +kernel⟩
def m137:MaskCensus.Menu:=⟨4250975835755869310,[1,2,3,4,5,6,10,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m138:MaskCensus.Menu:=⟨4250975835755871358,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m139:MaskCensus.Menu:=⟨4250973636732469374,[1,2,3,4,5,6,14,16,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m140:MaskCensus.Menu:=⟨4250975835772647542,[1,2,4,5,6,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m141:MaskCensus.Menu:=⟨4250975835772640374,[1,2,4,5,6,10,11,12,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m142:MaskCensus.Menu:=⟨4250975835768454262,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m143:MaskCensus.Menu:=⟨4250975835772648566,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m144:MaskCensus.Menu:=⟨4250975835768445046,[1,2,4,5,6,11,12,14,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m145:MaskCensus.Menu:=⟨3098054331165801598,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,61],by decide +kernel⟩
def m146:MaskCensus.Menu:=⟨4250975835772648558,[1,2,3,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m147:MaskCensus.Menu:=⟨4250975835772632190,[1,2,3,4,5,6,10,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m148:MaskCensus.Menu:=⟨16384,[14],by decide +kernel⟩
def m149:MaskCensus.Menu:=⟨4250975835772648574,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m150:MaskCensus.Menu:=⟨3098054324706557030,[1,2,5,6,10,11,12,13,16,17,18,19,20,21,22,23,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,61],by decide +kernel⟩
def m151:MaskCensus.Menu:=⟨4539205112412716158,[1,2,3,4,5,6,10,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m152:MaskCensus.Menu:=⟨4250974736261004414,[1,2,3,4,5,6,10,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m153:MaskCensus.Menu:=⟨4539205112412732534,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m154:MaskCensus.Menu:=⟨4250974736261020790,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m155:MaskCensus.Menu:=⟨4539205112412732526,[1,2,3,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m156:MaskCensus.Menu:=⟨4250974736261020782,[1,2,3,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m157:MaskCensus.Menu:=⟨4539205112412732542,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m158:MaskCensus.Menu:=⟨4250974736261020798,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m159:MaskCensus.Menu:=⟨4539205112412716134,[1,2,5,6,10,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m160:MaskCensus.Menu:=⟨4395091023831727222,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m161:MaskCensus.Menu:=⟨4106860647680015478,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,59,60,61],by decide +kernel⟩
def m162:MaskCensus.Menu:=⟨4539206211907583094,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m163:MaskCensus.Menu:=⟨4250975835755871350,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m164:MaskCensus.Menu:=⟨4395089924320099446,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m165:MaskCensus.Menu:=⟨4539206207612615806,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m166:MaskCensus.Menu:=⟨4250975831460904062,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m167:MaskCensus.Menu:=⟨4539205108100988030,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m168:MaskCensus.Menu:=⟨4539206211907583102,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m169:MaskCensus.Menu:=⟨4539206207612615798,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m170:MaskCensus.Menu:=⟨4539205112395955326,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m171:MaskCensus.Menu:=⟨4539206207629393022,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m172:MaskCensus.Menu:=⟨4539205108117765246,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m173:MaskCensus.Menu:=⟨3818630271545080958,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,60,61],by decide +kernel⟩
def m174:MaskCensus.Menu:=⟨3818630267250113662,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,60,61],by decide +kernel⟩
def m175:MaskCensus.Menu:=⟨3530399895393369214,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,60,61],by decide +kernel⟩
def m176:MaskCensus.Menu:=⟨576460752303423488,[59],by decide +kernel⟩
def m177:MaskCensus.Menu:=⟨3962745459620936830,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,60,61],by decide +kernel⟩
def m178:MaskCensus.Menu:=⟨3962745455325969534,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,60,61],by decide +kernel⟩
def m179:MaskCensus.Menu:=⟨3674515083469225086,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,60,61],by decide +kernel⟩
def m180:MaskCensus.Menu:=⟨3818629172033453182,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,58,60,61],by decide +kernel⟩
def m181:MaskCensus.Menu:=⟨4395091019553537142,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m182:MaskCensus.Menu:=⟨4106860643401825398,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,59,60,61],by decide +kernel⟩
def m183:MaskCensus.Menu:=⟨4539206207629393014,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m184:MaskCensus.Menu:=⟨4250975831477681270,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m185:MaskCensus.Menu:=⟨4395089920041909366,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m186:MaskCensus.Menu:=⟨4395091019536759934,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m187:MaskCensus.Menu:=⟨4106860643385048190,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,59,60,61],by decide +kernel⟩
def m188:MaskCensus.Menu:=⟨4395091019553537150,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m189:MaskCensus.Menu:=⟨4395091019536759926,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m190:MaskCensus.Menu:=⟨4106860643401825406,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,59,60,61],by decide +kernel⟩
def m191:MaskCensus.Menu:=⟨4395089920041909374,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m192:MaskCensus.Menu:=⟨4395091023848504438,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m193:MaskCensus.Menu:=⟨4106860647696792694,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,59,60,61],by decide +kernel⟩
def m194:MaskCensus.Menu:=⟨3818630267233336438,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,60,61],by decide +kernel⟩
def m195:MaskCensus.Menu:=⟨4539206211924360310,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m196:MaskCensus.Menu:=⟨3962745455309192310,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,60,61],by decide +kernel⟩
def m197:MaskCensus.Menu:=⟨4395089924336876662,[1,2,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m198:MaskCensus.Menu:=⟨3962745455309192318,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,60,61],by decide +kernel⟩
def m199:MaskCensus.Menu:=⟨4539206211924360318,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m200:MaskCensus.Menu:=⟨4503177414905396606,[1,2,3,4,5,6,8,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61],by decide +kernel⟩
def m201:MaskCensus.Menu:=⟨4539206211924360574,[1,2,3,4,5,6,8,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m202:MaskCensus.Menu:=⟨4503177414905396350,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61],by decide +kernel⟩
def m203:MaskCensus.Menu:=⟨4539206211924393086,[1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m204:MaskCensus.Menu:=⟨4395091023848537470,[1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m205:MaskCensus.Menu:=⟨4395091023848537214,[1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m206:MaskCensus.Menu:=⟨4539206211924393342,[1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m207:MaskCensus.Menu:=⟨4395091023848504702,[1,2,3,4,5,6,8,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m208:MaskCensus.Menu:=⟨4539206211924393854,[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m209:MaskCensus.Menu:=⟨4539206211924393318,[1,2,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/-- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((7*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 8,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (7*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((7*j:ℕ):ℤ)):=by
    rcases le_total 0 a with ha|ha
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (le_max_left _ _)
   dsimp only at base
   unfold pot
   linarith only [base,bound]
 · intro j hj z _ c
   have step:=hstep ⟨j,hj⟩ c
   dsimp only at step
   simp only [pot,Nat.cast_add,mul_add]
   linarith
 · intro z hz
   exact hend ⟨z,by omega⟩
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.TinyCentroids
/-- For at most three free owners the only nontrivial intermediate layer has
fifteen physical coordinate sums. The last-layer target is the required floor
minus the real quadratic tax, not a numerically guessed distance. -/
def price (n:ℕ)(rows:Table)(middle:Array ℤ)(r sh target:ℤ)(j z:ℕ):ℤ:=
 if j=0 then 0 else if j=1 then get rows 0 z else if j=n then target-tax r sh z else look middle z
def honest (rows:Table)(n:ℕ)(middle:Array ℤ)(r sh target large:ℤ):Prop:=
 (n=2 ∨ n=3) ∧
 (∀j:Fin (n+1),∀z:Fin (7*j.val+1),price n rows middle r sh target j.val z.val≤large) ∧
 (∀j:Fin n,∀z:Fin (7*j.val+1),∀k:Fin 8,
   price n rows middle r sh target (j.val+1) (z.val+k.val)≤
   price n rows middle r sh target j.val z.val+get rows j.val k.val)
instance(rows:Table)(n:ℕ)(mid:Array ℤ)(r sh target large:ℤ):Decidable (honest rows n mid r sh target large):=by unfold honest;infer_instance
theorem sound (rows:Table)(n:ℕ)(mid:Array ℤ)(r sh target large:ℤ)
 (good:honest rows n mid r sh target large):finalCheck n r sh target large rows=true:=by
 obtain ⟨len,cap,steps⟩:=good
 apply ordinaryFinalCheckOfPotentials rows large 1 n (price n rows mid r sh target) r sh target (by decide)
 · simp [price]
 · intro j hj z hz
   simpa only [one_mul] using cap ⟨j,by omega⟩ ⟨z,by change z < 7*j+1; omega⟩
 · intro j hj z hz k
   simpa only [one_mul] using steps ⟨j,hj⟩ ⟨z,by change z < 7*j+1; omega⟩ k
 · intro z hz
   have h0:n≠0:=by omega
   have h1:n≠1:=by omega
   simp only [price,h0,h1,if_false,if_true,one_mul]
   omega
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.TinyCentroids

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.PrefixBooks
open Finset Invoices SharedBank FastPhysicalAxes ActualAxisWheels BoundBooks
open RealPhysicalAxis8.SelfPaid.RationalMinorant
inductive Law where
 | ordinary (w:Option Wheel)
 | straight (den slope:ℤ)(offsets:Array ℤ)
 | tiny (mid:Array ℤ)
def bill (v:AxisPrices)(f:Frame)(r:ℤ)(l:Law):Bool:=match l with
 | .ordinary w=>numericalOnly v f r w
 | .straight d a b=>decide (shiftPaid v f ∧ ExplicitOriginalPrefix.test v.rows v.p.unpinned.size d a r v.shift v.floor v.large b)
 | .tiny mid=>decide (shiftPaid v f ∧ TinyCentroids.honest v.rows v.p.unpinned.size mid r v.shift v.floor v.large)
theorem trueBill (v:AxisPrices)(f:Frame)(r:ℤ)(l:Law)(h:bill v f r l=true):v.numerics f r:=by
 cases l with
 | ordinary w=>exact numericalTrue v f r w h
 | straight d a b=>
  obtain ⟨hs,hp⟩:=of_decide_eq_true h
  exact ⟨hs,ExplicitOriginalPrefix.sound _ _ _ _ _ _ _ _ _ hp⟩
 | tiny mid=>
  obtain ⟨hs,hp⟩:=of_decide_eq_true h
  exact ⟨hs,TinyCentroids.sound _ _ _ _ _ _ _ hp⟩
def axes (d:ℕ)(x y:AxisPrices)(u v:Law)(dx:x.a=false)(dy:y.a=true)(both:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d) : PaidFamily where
 divisorNumber:=d
 tariff:=.axes x y
 bill:=fun f _ r _=>(decide (∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned) && bill x f r u) && bill y f r v
 sound:=by
  intro f m r seats h
  obtain ⟨l,yr⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨inc,xr⟩:=Bool.and_eq_true_iff.mp l
  have one:=sameOwners x.p d f original (of_decide_eq_true inc)
  have two:y.p.truth f d:=both.symm ▸ one
  exact decide_eq_true ⟨dx,dy,one,trueBill x f r u xr,two,trueBill y f r v yr⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.PrefixBooks

end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd5affaac4
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,3,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),7168,2^60⟩),(⟨EasternCensus.owner34,false,#[#[806059,795819,793771,791723,789675,787627,785579,802133],#[14336,12288,10240,8192,6144,4096,2048,0],#[(-32427),(-34475),(-32427),(-34475),(-40619),(-50859),(-65195),0]],(-6),773632,2^60⟩,⟨EasternCensus.owner34,true,#[#[8363,6315,4267,0,(-4267),(-8533),(-12800),(-14848)],#[645461,641195,639147,741205,632832,628565,624299,620032],#[(-609963),(-628395),(-630443),(-634709),(-638976),(-643243),(-647509),(-645461)]],(-16),(-1),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-32256),(-23040),(-13824),(-4608),4608,13824,23040,32256]),(-40),50176,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-20307),(-14505),(-8703),(-2901),2901,8703,14505,20307]),(-28),(-1706),2^60⟩),(⟨EasternCensus.owner58,false,#[#[1024,5120,5120,8192,8192,4096,5120,4096],#[(-3072),(-4096),(-4096),(-4096),0,0,(-1024),(-5120)],#[0,1024,(-3072),0,0,0,4096,0]],(-26),0,2^60⟩,⟨EasternCensus.owner58,true,#[#[(-7168),(-4096),4096,(-3072),0,7168,0,(-7168)],#[7168,0,(-7168),1024,4096,(-3072),4096,154283],#[(-7168),(-3072),0,41301,1024,4096,0,(-7168)]],(-14),(-10240),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[456021,447829,443733,435541,441685,449877,455680,475136],#[(-16043),(-7851),(-2048),6144,12288,4096,0,(-8192)]],(-14),447829,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-27307),(-35499),(-27307),(-35499),(-27307),(-8192),0,8192],#[(-35499),(-27307),(-8192),0,67925,0,8192,0]],(-14),(-27307),2^60⟩),(⟨EasternCensus.owner68,false,#[#[107179,131755,144384,222208,181589,189781,214357,222549],#[(-107179),(-82603),(-74411),(-43349),(-37205),(-24576),0,8192],#[(-24576),0,12629,37205,49835,58027,82603,90795]],(-28),206165,2^60⟩,⟨EasternCensus.owner68,true,#[#[113664,92160,70656,49152,24576,0,(-21504),58709],#[113664,92160,70656,49152,24576,0,(-21504),(-43008)],#[0,(-21504),(-43008),(-11605),(-89088),(-113664),(-135168),(-156672)]],(-14),57344,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[(-59392),(-59392),(-59392),(-59392),(-59392),(-59392),(-59392),0],#[18432,0,0,0,6144,0,0,0]],(-21),(-55296),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-59392),(-59392),(-59392),(-59392),(-59392),(-59392),(-59392),(-59392)],#[59392,0,0,0,0,0,0,59392],#[0,0,0,18432,0,0,0,18432]],(-21),(-55296),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-768512),(-756224),(-743936),(-716971),(-731648),(-743936),(-768512),(-805376)],#[36864,49152,61440,73728,73728,61440,36864,0]],(-7),(-693248),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,73728,98304,110592,110592,98304,122880],#[(-10923),(-61440),(-36864),125781,152576,0,(-12288),24576]],(-21),99840,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,22528],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[34816,0,0,12288,0,0,0,34816],#[0,0,0,0,0,0,4096,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-45739),(-21163),0,24576,24576,0,(-4437),(-45739)],#[(-45739),(-21163),0,24576,24576,0,(-37205),(-122880)]],(-7),(-18091),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-66219),(-66219),(-20480),4096,4096,0,(-24576),(-66219)],#[(-41643),(-45739),0,24576,24576,24576,0,3072]],(-9),(-38571),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[(-4096),(-26624),(-16384),(-26624),(-20480),(-10240),(-10240),0],#[(-10240),0,0,10240,18432,6144,16384,8192]],(-14),(-10240),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-20480),(-30720),0,(-40960),(-36864),(-26624),(-24576),(-14336)],#[0,10240,12288,24576,26624,16384,16384,6144]],(-14),(-14336),2^60⟩),(⟨EasternCensus.owner76,false,#[#[1147221,1169749,1147221,1155413,1155413,1147221,1169749,1192277],#[0,22528,45056,36864,36864,45056,22528,106496]],(-14),1192277,2^60⟩,⟨EasternCensus.owner76,true,#[#[286720,0,(-22528),(-14336),(-14336),(-22528),6144,286720],#[83968,0,22528,14336,14336,22528,0,0]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[51200,26965,14336,(-6144),0,14336,34816,55296],#[(-55296),(-34816),(-14336),0,6144,(-14336),(-26965),(-47445)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[67584,(-5120),0,12288,16384,6144,26624,73728],#[(-20480),0,20480,10240,14336,26624,31744,11264]],(-14),26624,2^60⟩),(⟨EasternCensus.owner78,false,#[#[16384,(-12288),0,(-12288),(-3072),9216,8192,20480],#[(-12288),0,(-1024),11264,20480,8192,20480,8192]],(-14),8192,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-11264),(-11264),(-23552),(-19456),27648,1365,6144],#[(-13312),(-8533),0,12288,16384,4096,6485,(-6144)]],(-14),(-7168),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[34475,16043,6144,0,6144,9216,24576,58709],#[0,18432,33792,36864,173056,36864,26965,8533]],(-14),43008,2^60⟩,⟨EasternCensus.owner79,true,#[#[36864,18432,0,(-15701),(-42667),12629,31061,43008],#[(-11947),0,55296,73728,55296,31061,12629,(-5803)]],(-14),31061,2^60⟩),(⟨EasternCensus.owner81,false,#[#[0,(-206848),(-219136),(-247808),(-247808),(-231424),(-206848),0],#[(-14336),(-24576),0,16384,16384,(-12288),(-24576),(-14336)]],(-14),(-231424),2^60⟩,⟨EasternCensus.owner81,true,#[#[1319253,1329493,1304917,1288533,1288533,1304917,1329493,1536341],#[862549,852309,876885,893269,893269,876885,852309,862549]],(-14),2181802,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[212992,30720,12288,(-24576),(-24576),0,30720,45056],#[(-45056),(-30720),0,24576,24576,0,(-30720),(-45056)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[237568,55296,24576,0,0,30720,55296,237568],#[(-69632),(-55296),(-30720),0,0,(-24576),(-55296),(-69632)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[16384,0,(-41984),(-43008),(-50176),(-108544),(-124928),(-141312)],#[(-9899),(-26283),(-42667),(-37205),(-108203),(-109227),(-125611),(-167595)]],(-14),(-151211),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-90112),(-73728),(-57344),(-40960),40960,0,46421,62805],#[(-62805),(-16384),0,24576,40960,57344,73728,90112]],(-14),0,2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-5),(-3)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256000,155648,1278294,183296,526677,391168,605184,164864,3118080,155648,2227200,1278293,1216173,96256,1278297,183296,1292630,920918,537600,1278293,4887552,466944,601088,851969,1429163,1278293,6974464,253952,1278295,460800,296960,578560,6773760,32768,408576,443392,4849664,32768,5152768,32768,1012737,1427798,366592,32768,7275520,183296,1120257,443392,1028097,32768,1278293,527360,4963328,501760,1278293,32768,8881152,32768,405504,1569113,1278295],#[0,2848085,1933311,0,1546240,1943551,2893820,0,0,1546240,897024,602112,602112,897024,1550336,0,1923071,897024,360448,131072,131072,360448,897024,1967783,1546240,602112,131072,0,0,131072,602112,1546240,1546240,602112,131072,0,0,131072,602112,1552384,1926143,897024,360448,131072,131072,360448,897024,0,0,1546240,897024,602112,602112,897024,1558869,2905429,0,2855936,1941162,1546240,1550336,1951402,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924360822
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(8,⟨1,1,9216⟩,⟨1,1,5802⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m111,m111,m111,m111,m111,m111,m111,m111,m111,m111,m111,m2,m111,m16,m111,m111,m111,m111,m111,m111,m111,m111,m111,m4,m111,m111,m111,m111,m111,m5,m111,m111,m111,m111,m111,m7,m111,m111,m111,m89,m111,m87,m111,m111,m111,m111,m111,m10,m111,m111,m111,m111,m111,m111,m111,m9,m111,m111,m111,m12,m111,m111,m111,m111]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[820395,810155,808107,806059,804011,801963,799915,797867,795819,793771,791723,789675,787627,785579,802133]) (.tiny #[653824,649558,647510,645461,641194,636928,632661,628395,626347,624298,620032,615765,611499,607232,605184]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 9216 #[0,(-32256),(-64512),(-96768),(-129024)]) (.straight 1 5802 #[0,(-20307),(-40614),(-60921),(-81228)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-2048),(-3072),(-3072),(-3072),1024,1024,0,(-4096),0,0,0,3072,(-1024),0,(-1024)]) (.tiny #[0,(-7168),(-14336),(-11264),(-3072),(-10240),(-7168),0,(-7168),(-14336),(-6144),(-3072),(-10240),(-3072),147115]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[0,24576,32768,57344,69973,82602,107178,115370,139946,148138,165205,185344,197973,222549,230741]) (.tiny #[227328,205824,184320,162816,138240,113664,92160,70656,49152,24576,0,(-21504),(-43008),(-64512),15701]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,(-59392),(-59392)]) (.straight 1 0 #[0,(-59392),(-59392),(-59392)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartdd5affaac4
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4233605af8
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,3,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner14,false,(Array.replicate 10 #[(-182),(-130),(-78),(-26),26,78,130,182]),(-74),104,2^60⟩,⟨EasternCensus.owner14,true,(Array.replicate 10 #[(-8820),(-6300),(-3780),(-1260),1260,3780,6300,8820]),(-70),(-472),2^60⟩),(⟨EasternCensus.owner34,false,#[#[8101,0,(-2048),(-5720),(-5720),(-5720),(-23969),(-29044)],#[(-64718),(-66766),(-74867),(-45834),(-80586),(-88687),(-93762),(-98836)],#[0,(-2048),(-8010),(-10058),(-16202),(-26442),(-36682),(-51018)]],(-6),(-74867),2^60⟩,⟨EasternCensus.owner34,true,#[#[22879,17159,11440,46203,0,11440,(-11440),22879],#[17159,11440,5720,57445,(-5720),(-11440),(-17159),(-22879)],#[0,(-6144),(-11864),208264,(-17935),(-24079),(-34319),(-40463)]],(-16),(-9816),2^60⟩)),((⟨EasternCensus.owner45,false,(Array.replicate 5 #[182,130,78,26,(-26),(-78),(-130),(-182)]),(-42),(-182),2^60⟩,⟨EasternCensus.owner45,true,(Array.replicate 5 #[8820,6300,3780,1260,(-1260),(-3780),(-6300),(-8820)]),(-28),8820,2^60⟩),(⟨EasternCensus.owner58,false,#[#[(-263),383,(-2132),(-3067),935,0,646,(-3450)],#[8218,7284,6349,10350,9416,6900,7546,3450],#[(-3807),(-3161),(-4096),0,0,(-3545),(-2899),(-6995)]],(-26),288,2^60⟩,⟨EasternCensus.owner58,true,#[#[668656,669208,679316,673041,669854,679962,669854,663578],#[(-37625),(-41721),(-54009),3665,(-47088),(-53364),(-43255),80780],#[11091,15187,15738,41979,15833,16384,12288,0]],(-14),631030,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner66,false,#[#[18432,12288,6144,93079,6144,0,(-6144),(-7693)],#[7693,288663,0,(-6144),(-12288),(-6144),(-12288),(-18432)]],(-14),0,2^60⟩,⟨EasternCensus.owner66,true,#[#[0,(-18432),6932,111432,96624,25364,6932,(-23788)],#[(-805652),(-836372),(-811008),(-536497),(-549153),(-792576),(-811008),(-829440)]],(-10),(-804864),2^60⟩),(⟨EasternCensus.owner67,false,#[#[8192,0,(-2101),(-9741),(-9741),(-1549),6643,8192],#[(-9925),(-8743),(-551),78690,78690,0,(-2101),(-10293)]],(-14),(-2101),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-1995),(-10187),(-7352),(-15544),(-8875),(-6118),0,9058],#[(-187287),(-179095),(-172977),(-88117),(-163551),(-171743),(-168907),(-177099)]],(-14),(-179095),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[223390,246994,257129,280734,304338,314473,338078,348213],#[(-223390),(-199785),(-189650),(-166046),(-142441),(-132306),(-108702),(-98567)],#[(-58315),(-34711),(-24576),0,24576,32768,56373,66507]],(-28),189387,2^60⟩,⟨EasternCensus.owner68,true,#[#[32768,24576,0,(-8192),14178,(-73728),(-81920),58053],#[8192,0,(-24576),(-32768),(-57344),(-98304),(-106496),(-131072)],#[0,(-8192),(-32768),(-40960),(-21740),(-106496),(-114688),(-139264)]],(-14),(-98304),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),8192,(-4096)],#[63064,0,0,0,0,0,0,0],#[22104,0,0,0,0,0,0,22104]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,6091,0,0,0,0],#[22104,0,0,0,0,0,0,22104]],(-21),4096,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-36864),(-12288),0,12288,12288,32721,(-24576),(-2746)],#[(-36864),(-24576),0,170903,158615,0,(-24576),(-61440)]],(-7),(-23040),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,61440,73728,136893,86016,86016,86016],#[(-86016),(-49152),(-24576),(-12288),(-12288),(-12288),(-12288),0]],(-21),75264,2^60⟩),(⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[881611,861503,861503,861503,861503,861503,861503,881611],#[771991,771991,771991,771991,771991,771991,771991,771991]],(-21),1638102,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,18379,18379,0,0,38488],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-61230),(-24576),0,23893,23893,551,(-15437),(-60862)],#[(-226409),(-202516),(-165862),(-141286),(-141286),(-165862),(-215014),(-288742)]],(-7),(-199444),2^60⟩,⟨EasternCensus.owner74,true,#[#[287298,311874,336450,336450,361026,361026,336450,287298],#[(-182955),(-158379),(-158379),62333,0,(-109227),(-133803),(-182955)]],(-9),181143,2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-27048),(-27048),(-16808),(-27048),(-27048),0,(-27048),(-27048)],#[0,0,(-10240),0,0,(-10240),0,0]],(-14),(-27048),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,0,27048,0,0,10240,0,0],#[(-7404),(-7404),(-17644),2521,0,(-17644),(-7404),(-7404)]],(-14),(-7404),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-22528),6144,(-22528),(-20427),(-20427),(-22528),0,(-22528)],#[59020,(-22528),0,(-2101),(-2101),0,(-22528),0]],(-14),(-22528),2^60⟩,⟨EasternCensus.owner76,true,#[#[1151190,1179862,1151190,1153291,1153291,1151190,1179862,1151190],#[61121,(-20427),2101,0,0,2101,(-20427),61121]],(-14),1153291,2^60⟩),(⟨EasternCensus.owner77,false,#[#[50776,0,(-20480),(-40960),(-40960),(-20480),0,30296],#[(-61440),(-40960),(-20480),0,0,(-20480),(-40960),(-61440)]],(-14),(-40960),2^60⟩,⟨EasternCensus.owner77,true,#[#[850071,857659,837179,844095,823615,844095,864575,915351],#[122607,143087,163567,184047,163567,170483,150003,157591]],(-14),1007662,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-3147),0,(-12288),(-12288),21714,(-3147),0],#[(-12288),(-9141),(-12288),0,0,(-12288),(-9141),(-12288)]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner78,true,#[#[681879,669591,707978,669591,669591,707978,669591,681879],#[(-26471),0,(-26471),(-14183),(-4730),(-26471),(-14183),(-24423)]],(-14),655408,2^60⟩),(⟨EasternCensus.owner79,false,#[#[8611,(-9821),(-28253),(-46685),(-28253),(-18432),0,22159],#[(-9821),8611,27043,36864,55296,36864,18432,0]],(-14),8611,2^60⟩,⟨EasternCensus.owner79,true,#[#[483486,465054,446622,391326,442632,456180,474612,493044],#[(-36864),(-18432),0,46423,206849,46423,(-8873),(-27305)]],(-14),456180,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner80,false,#[#[(-13470),(-16725),0,12288,99170,12288,0,12288],#[(-16725),(-4437),(-16725),(-29013),(-16725),0,12288,9032]],(-14),(-4438),2^60⟩,⟨EasternCensus.owner80,true,#[#[6144,18432,6144,(-12288),0,(-12288),0,12288],#[0,12288,24576,12288,24576,12288,(-6144),6144]],(-14),12288,2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-831011),(-823191),(-845719),(-874391),(-874338),(-851863),(-823191),(-831011)],#[831011,823191,851863,874338,874391,845719,823191,831011]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[43380,51147,22475,0,0,22528,51200,43380],#[0,(-7820),20852,43380,43380,20904,(-7768),0]],(-14),43379,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[0,(-16756),(-47476),(-78196),(-78143),(-47476),(-16756),0],#[(-47476),(-30720),0,30667,30720,0,(-30720),(-47476)]],(-14),(-47476),2^60⟩,⟨EasternCensus.owner82,true,#[#[1147890,1131082,1100362,1069694,1069694,1100414,1131134,1147890],#[792471,809227,839947,870667,870667,839999,809279,792471]],(-14),1940361,2^60⟩),(⟨EasternCensus.owner83,false,#[#[124455,108071,91687,75303,26151,32768,16384,0],#[42535,26151,9767,16384,0,(-49152),(-65536),(-81920)]],(-14),42535,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-38676),(-16384),0,84126,108702,81290,103582,119966],#[(-103582),(-81290),(-64906),19220,0,16384,38676,55060]],(-14),16384,2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256130,155648,499410,183296,504179,397259,1276170,164864,3118080,155648,2227200,836297,1276170,151552,1279907,183296,1276168,1276172,553931,1276171,4887552,1276170,1276171,1276171,1502846,(-626582),6974464,1276171,1276172,466891,362443,580979,6773760,32768,1276170,449483,4849664,32768,5152768,32768,992027,1276171,307200,32768,7275520,183296,1276172,449483,1000608,32768,1837322,529779,1276171,1276170,1276171,32768,8881152,32768,1276171,1276171,1286228],#[0,2854041,1926271,0,1543821,1933832,2872289,0,2847031,1543821,890933,602112,602112,890933,1544503,0,1921335,890933,360448,131072,131072,360448,890933,1945227,1543821,602112,131072,0,0,131072,602112,1543821,1543821,602112,131072,0,0,131072,602164,1543821,1921887,890933,360448,131072,131072,360448,890933,0,0,1544084,890933,602112,602112,890933,1553641,2863861,0,2853673,1926637,1543821,1543821,1934200,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551359,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924361078
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,52⟩,⟨1,1,2520⟩),(8,⟨1,1,(-52)⟩,⟨1,1,(-2520)⟩)]
theorem extraOK:∀i s:Cell,(i=55 → s≠8) → chart.extra i s=true:=by
 have blocked55:∀s:Cell,s≠8 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h55
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m112,m112,m112,m112,m112,m112,m112,m112,m112,m112,m112,m2,m112,m16,m112,m112,m112,m112,m112,m112,m112,m112,m112,m4,m112,m112,m112,m112,m112,m5,m112,m112,m112,m112,m112,m7,m112,m112,m112,m89,m112,m87,m112,m112,m112,m112,m112,m10,m112,m112,m112,m112,m112,m112,m112,m111,m112,m112,m112,m12,m112,m112,m112,m112]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 52 #[0,(-182),(-364),(-546),(-728),(-910),(-1092),(-1274),(-1456),(-1638),(-1820)]) (.straight 1 2520 #[0,(-8820),(-17640),(-26460),(-35280),(-44100),(-52920),(-61740),(-70560),(-79380),(-88200)]) rfl rfl rfl EasternCensus.covers14,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-56617),(-64718),(-66766),(-74867),(-76915),(-80587),(-88687),(-93762),(-98836),(-103911),(-104556),(-112656),(-117731),(-122806),(-127880)]) (.tiny #[40038,34318,28599,22879,17159,11439,5719,0,(-5720),(-11440),(-17160),(-22880),(-28599),(-34319),0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-52) #[0,182,364,546,728,910]) (.straight 1 (-2520) #[0,8820,17640,26460,35280,44100]) rfl rfl rfl EasternCensus.covers45,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[7955,7021,6086,5151,4217,3282,7283,3187,3833,1318,383,4385,3450,4096,0]) (.tiny #[631031,626935,614647,615199,621568,615292,615844,625952,615845,609569,622766,616490,610214,620323,744358]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[0,23604,33739,57344,67479,91083,114688,124823,148427,158562,182167,205771,215906,239511,249646]) (.tiny #[40960,32768,8192,0,(-24576),(-65536),(-73728),(-98304),(-106496),(-131072),(-172032),(-180224),(-204800),(-212992),(-73019)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 0 #[0,0,861503,1633494]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137610+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart4233605af8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf96addfb4e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,3,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner12,false,(Array.replicate 11 #[2835,2025,1215,405,(-405),(-1215),(-2025),(-2835)]),(-76),405,2^60⟩,⟨EasternCensus.owner12,true,(Array.replicate 11 #[(-2835),(-2025),(-1215),(-405),405,1215,2025,2835]),(-84),2835,2^60⟩),(⟨EasternCensus.owner34,false,#[#[35453,26624,24576,22528,20480,18432,16384,14336],#[0,(-2048),(-4096),(-6144),(-8192),(-10240),(-12288),(-14336)],#[21117,19069,18432,16384,10240,0,(-10240),(-24576)]],(-6),43645,2^60⟩,⟨EasternCensus.owner34,true,#[#[16384,10240,8192,6144,5776,2048,0,(-26624)],#[(-16384),(-18432),(-24576),(-26624),17877,(-55296),(-57344),(-59392)],#[43008,40960,38912,36864,30720,24576,14336,0]],(-16),(-6144),2^60⟩)),((⟨EasternCensus.owner43,false,(Array.replicate 6 #[9464,6760,4056,1352,(-1352),(-4056),(-6760),(-9464)]),(-44),(-2704),2^60⟩,⟨EasternCensus.owner43,true,(Array.replicate 6 #[(-6755),(-4825),(-2895),(-965),965,2895,4825,6755]),(-42),0,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-175),(-125),(-75),(-25),25,75,125,175]),(-35),1336,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-693),(-495),(-297),(-99),99,297,495,693]),(-49),2130,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner57,false,(Array.replicate 4 #[4053,2895,1737,579,(-579),(-1737),(-2895),(-4053)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[(-1351),(-965),(-579),(-193),193,579,965,1351]),(-28),0,2^60⟩),(⟨EasternCensus.owner66,false,#[#[35966,24576,18432,0,(-30720),(-36864),(-34344),(-40488)],#[9768,3624,6144,0,227585,(-24576),(-55296),(-61440)]],(-14),(-30720),2^60⟩,⟨EasternCensus.owner66,true,#[#[(-786046),(-816766),(-835198),(-789811),(-827484),(-920055),(-938487),(-969207)],#[(-223216),(-253936),(-272368),0,(-53281),(-357225),(-375657),(-406377)]],(-10),(-1167847),2^60⟩)),((⟨EasternCensus.owner67,false,#[#[(-307011),(-315203),(-319488),(-327680),(-327680),(-319340),(-311148),(-309328)],#[(-10160),(-8340),0,76439,8192,0,(-4285),(-12477)]],(-14),(-319488),2^60⟩,⟨EasternCensus.owner67,true,#[#[6904,(-4285),(-9829),(-10160),(-10160),(-1968),0,8192],#[(-938478),(-930286),(-928318),(-920126),(-844882),(-920457),(-926001),(-934193)]],(-14),(-930286),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-29426),(-8192),0,21234,45769,53961,75195,83387],#[(-788836),(-767603),(-759411),(-734876),(-710341),(-702149),(-680915),(-672723)],#[(-53961),(-32727),(-24535),0,77937,32727,53961,62153]],(-28),(-643297),2^60⟩,⟨EasternCensus.owner68,true,#[#[73728,65536,40960,32768,8192,0,(-24576),64462],#[(-73728),(-81920),(-106496),(-114688),(-139264),(-163840),(-172032),(-196608)],#[(-797106),(-805298),(-829874),(-781784),(-862642),(-887218),(-895410),(-919986)]],(-14),(-919986),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-4096),8192,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,0,0,0,55296],#[2317,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,6144,6144,0,0,0],#[20480,0,0,20480,20480,0,0,20480]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-24576),0,12288,24576,66676,12288,(-12288),(-16250)],#[(-36244),(-23956),620,198083,12908,67066,(-23956),0]],(-7),(-10132),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-73728),(-36864),(-12288),0,0,(-12288),(-21185),(-8897)],#[(-64831),(-27967),(-3391),8897,21185,21185,12288,0]],(-21),1536,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[444928,444928,444928,444928,444928,444928,444928,444928],#[0,0,0,18432,18432,0,0,0],#[2317,0,0,0,0,0,4096,0]],(-21),449536,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-109056),(-109056),(-109056),(-109056),(-109056),(-109056),(-109056),(-109056)],#[104448,104448,104448,122880,104448,104448,104448,104448],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-27842),(-32768),0,16384,32768,32768,16384,(-16384)],#[0,49152,81920,277460,282131,81920,49152,65536]],(-21),83968,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-902292),(-884363),(-851595),(-782019),(-783214),(-851595),(-867979),(-875703)],#[(-57812),(-8660),109933,243114,40492,32768,16384,0]],(-21),(-833163),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-40440),(-4055),20521,31521,31521,6945,0,(-42757)],#[(-982500),(-971500),(-935114),(-910538),(-825330),(-935114),(-957158),(-985162)]],(-7),(-947907),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-479009),(-453883),(-429307),(-404731),(-404731),(-414572),(-439148),(-479009)],#[(-164758),(-174600),(-150024),0,(-197),(-100321),(-124897),(-160473)]],(-9),(-576259),2^60⟩),(⟨EasternCensus.owner75,false,#[#[2317,(-7923),0,(-10240),(-10240),0,(-889),0],#[(-10240),(-9351),(-10240),0,0,(-10240),(-2317),(-12557)]],(-14),(-10240),2^60⟩,⟨EasternCensus.owner75,true,#[#[2317,0,2317,(-7923),(-7923),2317,(-7923),2317],#[(-476325),(-466085),(-476325),(-457294),(-466085),(-476325),(-474008),(-476325)]],(-14),(-474008),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[0,28672,0,2048,2048,0,28672,305152],#[(-49152),(-20480),2048,0,0,2048,(-20480),59392]],(-14),2048,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),0,(-22528),(-20480),(-20480),(-22528),6144,282624],#[(-51200),(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),(-22528),2^60⟩),(⟨EasternCensus.owner77,false,#[#[125556,105076,86140,95232,95232,87188,107520,128000],#[(-677714),(-657234),(-636902),(-644946),(-644946),(-635855),(-654790),(-675270)]],(-14),(-549715),2^60⟩,⟨EasternCensus.owner77,true,#[#[20332,(-148),(-20628),(-12288),(-40960),(-20480),0,20480],#[(-148),20332,40812,61292,74696,40960,20480,0]],(-14),20332,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[26893,12288,12288,0,0,12288,12288,24576],#[(-516261),(-503973),(-503973),(-489637),(-488828),(-503973),(-503973),(-516261)]],(-14),(-491685),2^60⟩,⟨EasternCensus.owner78,true,#[#[24576,12288,12288,0,0,12288,12288,24576],#[(-12288),0,0,20811,12288,0,0,(-12288)]],(-14),12288,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-274840),(-293272),(-348568),(-311605),(-311654),(-304917),(-286485),(-268053)],#[0,18432,36864,43602,234871,80515,62083,6787]],(-14),(-268053),2^60⟩,⟨EasternCensus.owner79,true,#[#[18432,0,(-18432),(-25909),(-26106),(-18112),320,17052],#[(-16731),0,18432,212577,206236,18752,320,(-18112)]],(-14),320,2^60⟩)),((⟨EasternCensus.owner80,false,#[#[(-79802),(-92090),(-93657),(-81369),(-44505),(-7641),4647,0],#[(-92090),(-96737),(-59873),(-23009),(-10721),1567,0,(-12288)]],(-14),(-92090),2^60⟩,⟨EasternCensus.owner80,true,#[#[(-131150),(-118862),(-86016),(-49152),(-12288),0,20542,32830],#[(-20542),0,12288,49152,86016,118862,131150,143438]],(-14),12288,2^60⟩),(⟨EasternCensus.owner81,false,#[#[205069,0,(-28672),(-51200),(-51200),(-22528),0,(-8461)],#[(-42739),(-51200),(-28672),0,0,(-22528),(-51200),(-79872)]],(-14),(-51200),2^60⟩,⟨EasternCensus.owner81,true,#[#[367616,373760,345088,322560,322560,345088,373760,367616],#[(-45056),(-51200),(-22528),0,0,(-22528),(-51200),(-45056)]],(-14),322560,2^60⟩)))
def axisTuples5:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[162061,(-18432),(-49152),(-79872),(-79872),(-49152),(-18432),(-2317)],#[2317,18432,49152,79872,79872,49152,18432,0]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-18432),(-49152),(-79872),(-79872),(-49152),(-18432),159744],#[(-15360),3072,33792,64512,64512,33792,3072,(-15360)]],(-14),(-15360),2^60⟩),(⟨EasternCensus.owner83,false,#[#[96032,79648,72592,56208,39824,23440,16384,0],#[72592,56208,49152,32768,16384,0,(-7056),(-23440)]],(-14),72592,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-109364),(-97421),(-81037),(-64653),(-44711),(-28327),(-13654),0],#[(-97421),(-83767),(-69094),(-49152),(-32768),(-16384),0,11943]],(-14),(-97421),2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252286,155648,519168,183296,517206,397734,610186,164864,3118080,155648,2227200,519168,1033520,147456,1239168,519168,519170,519170,574735,124928,4887552,519168,632832,519171,519169,519168,6974464,124928,519173,466944,362496,582656,6773760,32768,519168,449536,2025395,32768,5152768,32768,519172,519173,307200,32768,7275520,183296,519170,449536,519172,32768,1949682,531456,1773225,505856,358400,32768,8881152,32768,519168,519172,519174],#[0,2859297,1935787,0,1544463,1938217,2882423,0,2852431,1542144,890880,602112,602112,890880,1546429,2858095,1932550,890880,360448,131072,131072,360448,890880,1938217,1542144,602112,131072,0,0,131072,602112,1542144,1542144,602112,131072,0,0,131072,602112,1542145,1930124,890880,360448,131072,131072,360448,891028,0,0,1549176,890880,602112,602112,890880,1550484,2872687,0,2856978,1930124,1542144,1542144,1933709,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank24,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank30,(Tariff.axes axisTuples5.1.1 axisTuples5.1.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,10,20],#[],#[],#[],#[4,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,9,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518847,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924393846
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-810)⟩,⟨1,1,810⟩),(8,⟨1,1,(-2704)⟩,⟨1,1,1930⟩),(9,⟨1,1,50⟩,⟨1,1,198⟩),(10,⟨1,1,(-1158)⟩,⟨1,1,386⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠15) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m113,m113,m113,m113,m113,m113,m113,m113,m113,m113,m113,m2,m113,m16,m113,m113,m113,m113,m113,m113,m113,m113,m113,m4,m113,m113,m113,m113,m113,m5,m113,m113,m113,m113,m113,m7,m113,m113,m113,m112,m113,m87,m113,m113,m113,m113,m113,m10,m113,m113,m113,m113,m113,m113,m113,m113,m113,m113,m113,m12,m113,m113,m113,m113]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-810) #[0,2835,5670,8505,11340,14175,17010,19845,22680,25515,28350,31185]) (.straight 1 810 #[0,(-2835),(-5670),(-8505),(-11340),(-14175),(-17010),(-19845),(-22680),(-25515),(-28350),(-31185)]) rfl rfl rfl EasternCensus.covers12,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[35453,26624,24576,22528,20480,18432,16384,14336,12288,10240,8192,6144,4096,2048,0]) (.tiny #[0,(-6144),(-8192),(-14336),(-16384),(-38912),(-45056),(-47104),(-49152),(-51200),(-53248),(-55296),(-81920),(-83968),(-86016)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-2704) #[0,9464,18928,28392,37856,47320,56784]) (.straight 1 1930 #[0,(-6755),(-13510),(-20265),(-27020),(-33775),(-40530)]) rfl rfl rfl EasternCensus.covers43,
PrefixBooks.axes 9 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 50 #[0,(-175),(-350),(-525),(-700),(-875),(-1050)]) (.straight 1 198 #[0,(-693),(-1386),(-2079),(-2772),(-3465),(-4158)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 (-1158) #[0,4053,8106,12159,16212]) (.straight 1 386 #[0,(-1351),(-2702),(-4053),(-5404)]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[(-818262),(-797029),(-788837),(-767603),(-759411),(-738177),(-713642),(-705450),(-684216),(-676024),(-651489),(-626954),(-618762),(-597528),(-589336)]) (.tiny #[0,(-8192),(-32768),(-40960),(-65536),(-90112),(-98304),(-122880),(-131072),(-155648),(-163840),(-188416),(-196608),(-221184),(-132146)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,444928,444928,444928]) (.straight 1 0 #[0,(-109056),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.1 axisTuples5.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartf96addfb4e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbcc4b70542
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,4,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner12,false,(Array.replicate 11 #[3997,2855,1713,571,(-571),(-1713),(-2855),(-3997)]),(-76),571,2^60⟩,⟨EasternCensus.owner12,true,(Array.replicate 11 #[(-4767),(-3405),(-2043),(-681),681,2043,3405,4767]),(-84),4767,2^60⟩),(⟨EasternCensus.owner34,false,#[#[18326,10029,6038,3990,0,(-6144),10451,(-14125)],#[14230,12182,8192,4202,0,16595,(-7981),8615],#[(-540321),(-544311),(-546359),(-548407),(-554551),(-564791),(-575031),(-589367)]],(-6),(-524043),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-4413),(-10557),(-14970),(-18749),13702,(-35768),(-10557),(-4413)],#[4413,0,(-6144),(-10557),(-16701),(-26941),(-31354),(-35768)],#[0,(-14336),(-18749),161188,(-29306),(-35450),(-43960),(-50104)]],(-16),(-58613),2^60⟩)),((⟨EasternCensus.owner43,false,(Array.replicate 6 #[(-4928),(-3520),(-2112),(-704),704,2112,3520,4928]),(-44),1408,2^60⟩,⟨EasternCensus.owner43,true,(Array.replicate 6 #[3521,2515,1509,503,(-503),(-1509),(-2515),(-3521)]),(-42),0,2^60⟩),(⟨EasternCensus.owner66,false,#[#[(-18432),(-24576),(-30720),(-36864),(-18432),0,6144,0],#[(-18432),(-24576),(-6144),235533,18432,12288,6144,0]],(-14),(-18432),2^60⟩,⟨EasternCensus.owner66,true,#[#[0,(-30720),(-73728),12284,(-73728),(-92160),(-110592),(-141312)],#[(-743412),(-761844),(-755700),(-761844),(-532602),(-810996),(-854004),(-884724)]],(-8),(-829428),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[474648,457785,453912,445720,445986,454178,462370,470562],#[(-8192),0,8192,16384,16651,8459,4585,(-3607)]],(-14),462370,2^60⟩,⟨EasternCensus.owner67,true,#[#[13870,2613,(-4085),(-12277),(-8192),0,4585,16651],#[(-164738),(-156546),(-151961),(-143769),(-71623),(-147875),(-131970),(-162531)]],(-14),(-151961),2^60⟩),(⟨EasternCensus.owner68,false,#[#[0,16793,25626,42419,51253,60087,76879,85713],#[0,16793,25626,42419,51253,60087,76879,85713],#[0,16793,25626,42419,139791,60087,76879,85713]],(-28),170784,2^60⟩,⟨EasternCensus.owner68,true,#[#[51448,43256,24576,16384,8192,0,(-18680),(-26872)],#[(-32768),(-40960),(-59640),(-67832),(-9903),(-94704),(-102896),(-121575)],#[70128,61936,43256,35064,92992,8192,0,(-18680)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[1139234,1139234,1139234,1139234,1139234,1139234,1139234,1139234],#[0,0,0,0,0,0,0,0],#[871970,871970,871970,871970,871970,871970,871970,871970]],(-21),2015300,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[938530,938530,938530,938530,938530,938530,938530,938530],#[0,(-20480),(-20480),0,0,(-20480),(-20480),0]],(-21),922146,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-43244),(-18668),0,12288,55461,0,(-24576),(-61440)],#[(-43244),(-24576),0,12288,12288,68934,(-24576),(-61440)]],(-7),(-29420),2^60⟩,⟨EasternCensus.owner71,true,(Array.replicate 2 #[(-73728),(-36864),(-12288),0,0,0,(-12288),(-12288)]),(-21),(-10752),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[32256,32256,32256,32256,32256,32256,32256,32256],#[0,(-36864),(-36864),(-36864),(-36864),(-36864),(-36864),0],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,(-36864),(-36864),(-36864),(-36864),(-36864),(-36864),0],#[795170,795170,795170,795170,795170,795170,795170,795170]],(-21),762914,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-57143),(-48813),(-16045),339,45795,0,(-16384),(-49152)],#[(-693346),(-690290),(-657522),(-434741),(-434741),(-657522),(-690290),(-690629)]],(-21),(-688242),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-89697),(-73753),(-40985),29799,(-24601),(-40985),(-57369),(-73753)],#[(-49152),0,118917,256244,255888,32768,16384,0]],(-21),(-22553),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-98304),(-49152),(-24576),0,0,(-14802),(-73728),(-147456)],#[(-175524),(-150948),(-101796),(-77220),0,(-101796),(-144423),(-170461)]],(-7),(-172452),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-73728),(-24576),0,24576,73728,0,(-24576),(-73728)],#[(-203230),(-227806),(-203230),(-32769),(-32769),(-129502),(-154078),(-202963)]],(-9),(-200158),2^60⟩),(⟨EasternCensus.owner75,false,#[#[0,(-11428),(-11428),(-21668),(-21401),(-11161),(-10240),0],#[(-10240),0,921,11161,11428,1188,1188,(-9052)]],(-14),(-10240),2^60⟩,⟨EasternCensus.owner75,true,#[#[739772,729532,728610,718370,718370,728610,729799,740039],#[292005,302245,303433,313673,321137,303433,302512,292272]],(-14),1032043,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-973346),(-944674),(-973346),(-965154),(-965154),(-973346),(-950818),(-973346)],#[1036834,950818,973346,965154,965154,973346,950818,1036834]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),6144,(-22528),(-14336),(-14336),(-22528),0,(-22528)],#[22528,0,22528,14336,14336,22528,0,86016]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[20480,0,6042,(-14438),(-14438),6042,0,20480],#[(-14438),6042,0,20480,20480,0,6042,(-14438)]],(-14),6042,2^60⟩,⟨EasternCensus.owner77,true,#[#[870480,850000,868898,877090,848418,868898,862856,912008],#[141392,161872,155830,176310,195208,155830,174728,154248]],(-14),1024728,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-15005),(-16147),(-28435),(-27026),(-14738),(-12288),0],#[248492,260780,263230,275518,276927,264639,263497,251209]],(-14),248492,2^60⟩,⟨EasternCensus.owner78,true,#[#[719797,705461,705058,692770,692770,705058,707776,720064],#[0,12288,15005,27293,27293,15005,14603,2315]],(-14),720063,2^60⟩),(⟨EasternCensus.owner79,false,#[#[487970,455679,409778,391346,437514,441832,460264,487970],#[0,18432,36864,229459,235869,68918,50486,4585]],(-14),478696,2^60⟩,⟨EasternCensus.owner79,true,#[#[48752,30320,9774,0,(-4573),13859,32291,50723],#[(-40949),(-22517),(-4085),14347,9774,0,(-18432),(-38978)]],(-14),9774,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner80,false,#[#[15715,23589,11301,134499,(-37851),(-12377),(-89),0],#[(-89),0,25474,37762,254596,(-11390),(-23678),(-15804)]],(-14),(-89),2^60⟩,⟨EasternCensus.owner80,true,#[#[(-199727),(-187439),(-150575),(-113711),(-23787),(-87065),(-74777),(-62489)],#[(-38933),(-26645),(-14357),0,36864,73728,86016,98304]],(-14),(-101423),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-12288),0,(-28672),(-45056),(-45056),(-28672),0,208896],#[(-28672),0,28672,45056,45056,28672,0,12288]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[1352226,1143330,1131042,1098274,1098274,1114658,1143330,1131042],#[0,(-12288),16384,32768,32768,16384,(-12288),0]],(-14),1131042,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[184320,0,(-12288),(-43008),(-43008),(-18432),0,12288],#[821794,834082,852514,877090,877090,846370,834082,821794]],(-14),834082,2^60⟩,⟨EasternCensus.owner82,true,#[#[1298978,1114658,1096226,1071650,1071650,1096226,1114658,1126946],#[(-30720),(-18432),0,24576,24576,0,(-18432),(-30720)]],(-14),1096226,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-8097),(-24481),(-36894),(-20510),0,(-72154),(-84567),(-100951)],#[28797,12413,0,(-16384),(-51645),(-35261),(-47674),(-64058)]],(-14),(-72155),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-50495),(-38082),(-21698),(-5314),0,16384,32768,45181],#[(-190284),(-177871),(-161487),(-86778),(-139789),(-123405),(-107021),(-94608)]],(-14),(-145103),2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253832,155648,473689,183296,500825,391168,602112,164864,3118080,155648,2227200,1294885,1026611,1294882,1249251,215552,1294885,886785,1294883,(-842274),4887552,1294882,1294883,1294885,1294885,1294882,6974464,1294882,1294886,460800,1294882,576512,6773760,32768,334848,443392,1294886,32768,5152768,32768,1294884,1294889,1294882,32768,7275520,183296,1294885,1294882,1294884,32768,1294884,525312,1294887,1294882,442368,32768,8881152,32768,1294882,1294889,1294886],#[0,2859611,1940167,1548288,0,1944253,2884181,0,2859609,1548288,897024,602112,602112,897024,1548288,2865069,1934892,897024,360448,131072,131072,360448,897024,1947749,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,1548555,1934893,897024,360448,131072,131072,360448,897024,0,0,1550899,897024,602112,602112,897024,1552870,2866401,0,2864190,1934891,1548288,1548288,1938976,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[25],#[17],#[4,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924393838
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1142)⟩,⟨1,1,1362⟩),(8,⟨1,1,1408⟩,⟨1,1,(-1006)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m114,m114,m114,m114,m114,m114,m114,m114,m114,m114,m114,m2,m114,m14,m114,m114,m114,m114,m114,m114,m114,m114,m114,m4,m114,m114,m114,m114,m114,m5,m114,m114,m114,m114,m114,m7,m114,m114,m114,m114,m114,m87,m114,m114,m114,m114,m114,m10,m114,m114,m114,m114,m114,m114,m114,m114,m114,m114,m114,m12,m114,m114,m114,m114]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1142) #[0,3997,7994,11991,15988,19985,23982,27979,31976,35973,39970,43967]) (.straight 1 1362 #[0,(-4767),(-9534),(-14301),(-19068),(-23835),(-28602),(-33369),(-38136),(-42903),(-47670),(-52437)]) rfl rfl rfl EasternCensus.covers12,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[32556,24259,20268,18220,14230,8086,6038,105,(-1943),(-6144),(-9923),(-14125),2470,(-22106),(-5510)]) (.tiny #[0,(-6144),(-10557),(-16701),(-21114),(-31355),(-37498),(-41912),(-46325),(-52469),(-62709),(-67122),(-71536),(-46325),(-40181)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1408 #[0,(-4928),(-9856),(-14784),(-19712),(-24640),(-29568)]) (.straight 1 (-1006) #[0,3521,7042,10563,14084,17605,21126]) rfl rfl rfl EasternCensus.covers43,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[0,16793,25626,42419,51252,60087,76879,85713,102505,111339,120174,136966,145800,162592,171426]) (.tiny #[18680,10488,(-8192),(-16384),(-35064),(-43256),(-51448),(-70128),(-78320),(-96999),(-105191),(-113384),(-121576),(-140255),(-148447)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,1139234,1139234,2011204]) (.straight 1 0 #[0,0,938530,918050]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,32256,(-4608),(-4608)]) (.straight 1 0 #[0,0,(-36864),758306]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137599+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartbcc4b70542
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,14,56,0,0,0,15,0,62,0,0,40,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner2,false,(Array.replicate 22 #[(-3192),(-2280),(-1368),(-456),456,1368,2280,3192]),(-154),0,2^60⟩,⟨EasternCensus.owner2,true,(Array.replicate 22 #[(-637),(-455),(-273),(-91),91,273,455,637]),(-154),0,2^60⟩),(⟨EasternCensus.owner6,false,(Array.replicate 13 #[(-3192),(-2280),(-1368),(-456),456,1368,2280,3192]),(-73),(-8152),2^60⟩,⟨EasternCensus.owner6,true,(Array.replicate 13 #[(-637),(-455),(-273),(-91),91,273,455,637]),(-93),603,2^60⟩)),((⟨EasternCensus.owner15,false,(Array.replicate 9 #[(-511),(-365),(-219),(-73),73,219,365,511]),(-72),657,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-6636),(-4740),(-2844),(-948),948,2844,4740,6636]),(-70),6636,2^60⟩),(⟨EasternCensus.owner30,false,(Array.replicate 7 #[(-4949),(-3535),(-2121),(-707),707,2121,3535,4949]),(-56),4949,2^60⟩,⟨EasternCensus.owner30,true,(Array.replicate 7 #[(-1029),(-735),(-441),(-147),147,441,735,1029]),(-44),(-735),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[4120,3593,1545,(-4599),0,(-11269),(-13317),(-8718)],#[(-4336),(-6384),(-12528),(-13054),0,(-10503),(-21773),(-17174)],#[526,0,(-2048),(-4096),84671,(-16384),(-26624),8110]],(-6),(-8409),2^60⟩,⟨EasternCensus.owner34,true,#[#[45056,43008,36864,30720,24576,18432,12288,6144],#[32768,30720,24576,18432,12288,6144,0,(-6144)],#[91135,26624,24576,18432,12288,6144,0,(-6144)]],(-16),65536,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-19285),(-13775),(-8265),(-2755),2755,8265,13775,19285]),(-43),20821,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-37),1536,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner51,false,(Array.replicate 5 #[(-12579),(-8985),(-5391),(-1797),1797,5391,8985,12579]),(-25),(-18231),2^60⟩,⟨EasternCensus.owner51,true,(Array.replicate 5 #[(-4837),(-3455),(-2073),(-691),691,2073,3455,4837]),(-49),10519,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[(-16579),(-20675),(-12386),(-4096),0,(-1445),(-2891),(-6987)],#[1445,0,8290,409403,315049,19230,15134,11038],#[(-13689),207092,(-16579),(-4291),0,4096,0,(-4096)]],(-26),(-5542),2^60⟩,⟨EasternCensus.owner58,true,#[#[(-24266),(-16229),(-8192),(-16229),(-16074),(-8037),0,(-8037)],#[228,(-16229),(-8192),(-155),0,(-8037),0,8037],#[(-8037),0,4096,8192,4096,8192,12288,8192]],(-14),(-28207),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-12579),(-8985),(-5391),(-1797),1797,5391,8985,12579]),(-35),763,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-4837),(-3455),(-2073),(-691),691,2073,3455,4837]),(-35),1869,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-12579),(-8985),(-5391),(-1797),1797,5391,8985,12579]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-4837),(-3455),(-2073),(-691),691,2073,3455,4837]),(-28),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[375971,302831,315309,331693,344171,356648,373032,381224],#[(-133657),(-116893),(-104795),(-92317),(-75933),(-63456),(-46692),(-38500)],#[(-62010),278961,(-32768),(-8192),0,8192,24956,33148]],(-28),280714,2^60⟩,⟨EasternCensus.owner68,true,#[#[11698,0,(-8192),(-19890),(-20785),(-39781),(-47973),(-59671)],#[31589,19890,11698,0,(-8192),(-19890),(-28082),(-39781)],#[83215,47973,39781,119175,19890,8192,0,(-3444)]],(-14),28082,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[14073,17597,22521,29129,30041,30041,35563,40487],#[0,(-48007),(-42485),(-37561),(-32039),(-32039),(-30041),(-24519)],#[(-15968),(-15968),(-10446),0,0,0,1998,12704]],(-21),(-13870),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-6907),(-5475),(-2763),(-1331),0,(-1878),834,2266],#[1006826,957325,958757,961469,962988,962901,962353,1029973],#[841276,838246,839677,849437,850955,843821,843274,869022]],(-21),1803363,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-24576),0,24576,36864,36864,24576,0,(-14603)],#[12288,36864,61440,179922,73728,61440,36864,0]],(-7),50688,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-98304),(-61440),(-24576),41299,47398,12288,0,12288],#[(-696120),(-659256),(-634680),(-622392),(-610104),(-610104),(-622392),(-585528)]],(-21),(-608568),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-8764),(-2886),0,2886,8220,11650,14536,233420],#[20933,(-2886),0,7852,8764,11650,15080,50008],#[(-20415),(-5598),(-11650),(-8764),(-3253),0,2886,8257]],(-21),7493,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-6881),(-5362),(-4144),(-3441),(-1519),0,0,1922],#[0,(-23212),(-23212),(-21290),(-19369),(-19068),(-17850),27746],#[(-7284),(-5362),(-3441),(-3441),(-1922),0,703,15863]],(-21),(-22045),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-63430),87855,(-24576),0,0,114243,(-27327),(-73335)],#[(-63430),0,(-16807),0,86598,(-24576),10952,(-97463)]],(-7),(-60358),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-72156),(-47580),(-24576),0,1519,9620,(-23057),(-49009)],#[(-314729),(-313210),(-288634),(-265630),(-145608),(-224904),(-265630),(-301251)]],(-9),(-310138),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[702945,694307,684067,694307,696225,706465,696225,706465],#[(-10240),0,(-10240),0,1918,162864,1918,(-6720)]],(-14),696225,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-297),(-10537),(-9809),(-9672),568,3238,13478],#[0,10240,12910,23150,23287,24015,13775,21285]],(-14),13478,2^60⟩),(⟨EasternCensus.owner76,false,#[#[261265,0,(-17910),(-19157),(-18244),(-14832),16588,296322],#[53724,(-11845),10683,14095,15008,25219,0,(-26677)]],(-14),(-4149),2^60⟩,⟨EasternCensus.owner76,true,#[#[1157047,1179575,1160038,1157720,1159051,1160585,1183113,1160585],#[0,(-22528),0,1534,2865,547,(-18990),76716]],(-14),1160585,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[36421,0,8122,(-8094),(-3086),17394,15452,61574],#[(-20480),0,(-1942),28341,23546,7330,15452,(-5028)]],(-14),15452,2^60⟩,⟨EasternCensus.owner77,true,#[#[875615,837787,842543,824464,825870,846350,842587,897975],#[(-20480),0,(-3763),21463,27807,44,4800,(-349)]],(-14),842587,2^60⟩),(⟨EasternCensus.owner78,false,#[#[692249,704537,692249,682587,684505,696793,684505,696793],#[0,187577,0,17033,14206,4544,(-7744),4544]],(-14),696793,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-13880),(-14177),(-13450),(-25738),(-24576),(-12288),0,(-402)],#[402,0,12288,24576,25738,13450,14177,22711]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[18432,0,(-55296),(-53457),1839,20271,1839,22976],#[(-57135),478171,(-57135),(-1839),16593,539876,0,(-55296)]],(-14),(-36864),2^60⟩,⟨EasternCensus.owner79,true,#[#[463986,462873,444441,389145,444441,462873,481305,462873],#[0,(-18432),0,218300,212111,55296,0,(-1112)]],(-14),462873,2^60⟩),(⟨EasternCensus.owner81,false,#[#[175692,(-11845),(-31979),(-48942),(-44520),(-21992),0,8159],#[(-8159),0,21992,44520,48942,31979,11845,20513]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-846592),(-828124),(-845262),(-868559),(-867228),(-838556),(-823674),(-607504)],#[822356,823674,838556,867228,868559,845262,828124,846592]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[1100879,1083458,1067446,1042291,1046714,1077434,1099863,1129551],#[(-52117),(-21269),0,30720,35142,9988,(-6024),(-23445)]],(-14),1077433,2^60⟩,⟨EasternCensus.owner82,true,#[#[18379,12270,(-1513),(-32233),(-30720),0,16720,208315],#[(-24236),1658,18379,50794,50612,19892,6108,0]],(-14),18378,2^60⟩),(⟨EasternCensus.owner83,false,#[#[65536,49152,0,16384,0,304521,0,(-16384)],#[(-116114),(-132498),(-148882),(-132498),(-148882),(-132498),(-148882),(-198034)]],(-14),(-132498),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-98304),(-81920),(-65536),9173,0,(-16384),0,57406],#[(-16384),0,16384,0,95835,65536,81920,98304]],(-14),0,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114871,140471,259483,160945,536491,191899,517164,400215,595029,168522,3118080,159306,2227200,819911,1287211,183266,1287209,191142,1296649,908621,1287205,1287203,4887552,1287205,1287204,1287214,1412994,(-671048),6974464,1287203,1287209,469847,1287203,2124800,6773760,32768,402579,452439,4849664,32768,5152768,32768,1017014,3385344,329794,32768,7275520,191899,1141605,1287203,1056328,32768,1291023,541051,4963328,506679,1287203,32768,8881152,32768,478011,1291026,1287209],#[0,2802040,1904088,1514184,1515884,1925573,2857440,0,0,0,874370,589366,590879,879060,0,0,1894586,879648,352589,131072,131072,353473,885128,1965831,1524180,592702,131072,0,0,131072,597152,1553200,1530603,597126,131072,0,0,131618,602486,1555026,0,892372,360110,132166,133496,364254,898646,0,0,1540879,896896,607284,607284,901588,1566305,2961675,0,2841938,1945415,1549240,1551966,1974885,0,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank14,bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539205112412716158
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,912⟩,⟨1,1,182⟩),(3,⟨1,1,912⟩,⟨1,1,182⟩),(4,⟨1,1,146⟩,⟨1,1,1896⟩),(5,⟨1,1,1414⟩,⟨1,1,294⟩),(7,⟨1,1,5510⟩,⟨1,1,0⟩),(8,⟨1,1,4096⟩,⟨1,1,4096⟩),(9,⟨1,1,3594⟩,⟨1,1,1382⟩),(11,⟨1,1,3594⟩,⟨1,1,1382⟩),(13,⟨1,1,3594⟩,⟨1,1,1382⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m151,m151,m151,m151,m151,m151,m151,m151,m151,m151,m151,m2,m151,m117,m151,m151,m151,m151,m151,m152,m151,m151,m151,m4,m151,m151,m151,m151,m151,m5,m151,m151,m151,m151,m148,m7,m151,m151,m151,m89,m151,m87,m151,m151,m55,m151,m151,m10,m151,m151,m151,m151,m151,m151,m151,m9,m151,m151,m151,m12,m151,m151,m151,m151]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 912 #[0,(-3192),(-6384),(-9576),(-12768),(-15960),(-19152),(-22344),(-25536),(-28728),(-31920),(-35112),(-38304),(-41496),(-44688),(-47880),(-51072),(-54264),(-57456),(-60648),(-63840),(-67032),(-70224)]) (.straight 1 182 #[0,(-637),(-1274),(-1911),(-2548),(-3185),(-3822),(-4459),(-5096),(-5733),(-6370),(-7007),(-7644),(-8281),(-8918),(-9555),(-10192),(-10829),(-11466),(-12103),(-12740),(-13377),(-14014)]) rfl rfl rfl EasternCensus.covers2,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 912 #[0,(-3192),(-6384),(-9576),(-12768),(-15960),(-19152),(-22344),(-25536),(-28728),(-31920),(-35112),(-38304),(-41496)]) (.straight 1 182 #[0,(-637),(-1274),(-1911),(-2548),(-3185),(-3822),(-4459),(-5096),(-5733),(-6370),(-7007),(-7644),(-8281)]) rfl rfl rfl EasternCensus.covers6,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 146 #[0,(-511),(-1022),(-1533),(-2044),(-2555),(-3066),(-3577),(-4088),(-4599)]) (.straight 1 1896 #[0,(-6636),(-13272),(-19908),(-26544),(-33180),(-39816),(-46452),(-53088),(-59724)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1414 #[0,(-4949),(-9898),(-14847),(-19796),(-24745),(-29694),(-34643)]) (.straight 1 294 #[0,(-1029),(-2058),(-3087),(-4116),(-5145),(-6174),(-7203)]) rfl rfl rfl EasternCensus.covers30,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[(-216),(-2264),(-8408),(-8935),(-10983),(-17127),(-17653),(-23797),(-25845),(-26372),(-21773),(-33042),(-35090),(-30491),(-25892)]) (.tiny #[77824,75776,69632,63488,57344,51200,45056,38912,36864,30720,24576,18432,12288,6144,0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 5510 #[0,(-19285),(-38570),(-57855),(-77140),(-96425)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 3594 #[0,(-12579),(-25158),(-37737),(-50316),(-62895)]) (.straight 1 1382 #[0,(-4837),(-9674),(-14511),(-19348),(-24185)]) rfl rfl rfl EasternCensus.covers51,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[(-15134),(-19230),(-20675),(-12386),(-4096),0,(-1446),(-5542),(-9637),(-1348),6942,11038,9593,8147,4051]) (.tiny #[(-24038),(-40495),(-32458),(-24421),(-32458),(-32303),(-24266),(-16229),(-24266),(-24111),(-16074),(-8037),(-16074),(-8037),0]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 3594 #[0,(-12579),(-25158),(-37737),(-50316),(-62895)]) (.straight 1 1382 #[0,(-4837),(-9674),(-14511),(-19348),(-24185)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 3594 #[0,(-12579),(-25158),(-37737),(-50316)]) (.straight 1 1382 #[0,(-4837),(-9674),(-14511),(-19348)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[242314,169174,181652,198036,210514,222991,239375,247567,264331,276429,288907,305291,317768,334532,342724]) (.tiny #[43287,31588,19890,11698,0,(-8192),(-19891),(-28083),(-39781),(-47973),(-59671),(-67863),(-79562),(-87754),(-99452)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[14073,(-33934),(-30410),(-25486),(-19964),(-17966),(-17966),(-12444),(-7520),(-1998),(-1998),0,5522,10446,15968]) (.tiny #[999919,950418,951850,953282,955994,955994,955446,956878,959590,961022,961023,960475,963187,964619,1032239]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[12169,(-11650),(-8764),(-2886),0,2886,6316,11650,14536,17966,23300,26186,29616,64544,283428]) (.tiny #[(-6881),(-30093),(-30093),(-28574),(-27356),(-26653),(-24731),(-23212),(-23212),(-21291),(-19369),(-19068),(-17850),(-15928),29668]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart835790be6c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,62,0,0,40,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner2,false,(Array.replicate 22 #[(-1855),(-1325),(-795),(-265),265,795,1325,1855]),(-154),0,2^60⟩,⟨EasternCensus.owner2,true,(Array.replicate 22 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-154),0,2^60⟩),(⟨EasternCensus.owner6,false,(Array.replicate 13 #[(-1484),(-1060),(-636),(-212),212,636,1060,1484]),(-73),(-3516),2^60⟩,⟨EasternCensus.owner6,true,(Array.replicate 13 #[0,0,0,0,0,0,0,0]),(-93),512,2^60⟩)),((⟨EasternCensus.owner15,false,(Array.replicate 9 #[(-231),(-165),(-99),(-33),33,99,165,231]),(-72),297,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-1638),(-1170),(-702),(-234),234,702,1170,1638]),(-70),1638,2^60⟩),(⟨EasternCensus.owner30,false,(Array.replicate 7 #[(-4522),(-3230),(-1938),(-646),646,1938,3230,4522]),(-58),5814,2^60⟩,⟨EasternCensus.owner30,true,(Array.replicate 7 #[(-385),(-275),(-165),(-55),55,165,275,385]),(-50),55,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[2048,0,(-2048),(-3442),(-1527),388,2302,10500],#[(-2048),(-4096),(-6144),(-4229),(-2315),(-400),1514,9712],#[6144,4096,2048,0,(-2048),(-8192),(-18432),(-32768)]],(-6),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[13605,11557,7826,9033,6144,0,(-2889),22186],#[452,(-1596),(-4485),(-7374),(-10263),(-13153),(-16042),(-22186)],#[(-59889),(-151619),(-153667),(-159811),0,(-82849),(-168479),(-157834)]],(-16),(-160201),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-45),56832,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-19915),(-14225),(-8535),(-2845),2845,8535,14225,19915]),(-43),21451,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner51,false,(Array.replicate 5 #[(-5775),(-4125),(-2475),(-825),825,2475,4125,5775]),(-25),(-7539),2^60⟩,⟨EasternCensus.owner51,true,(Array.replicate 5 #[(-1638),(-1170),(-702),(-234),234,702,1170,1638]),(-49),4578,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[3671,0,11863,2771,6867,10963,7292,5967],#[(-442640),(-446310),2983,(-42842),(-447210),0,(-439018),(-448110)],#[(-3621),(-7292),(-3196),900,(-425),182763,0,(-1325)]],(-26),(-444439),2^60⟩,⟨EasternCensus.owner58,true,#[#[801640,803947,808043,804013,798963,803059,804346,800316],#[(-338134),(-342164),0,(-322188),(-340811),(-345860),(-341764),(-333605)],#[317478,321574,323881,319785,314735,318831,320184,316154]],(-14),779660,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5775),(-4125),(-2475),(-825),825,2475,4125,5775]),(-35),1735,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1638),(-1170),(-702),(-234),234,702,1170,1638]),(-35),2326,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5775),(-4125),(-2475),(-825),825,2475,4125,5775]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1638),(-1170),(-702),(-234),234,702,1170,1638]),(-28),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-16748),0,16748,33495,41687,50606,58798,66990],#[(-17111),(-8192),0,16748,41324,50243,58435,66627],#[(-66627),(-58435),(-49516),6967,(-8192),0,8919,17111]],(-28),66990,2^60⟩,⟨EasternCensus.owner68,true,#[#[52531,27955,13977,0,2631,(-38553),(-63129),(-77107)],#[0,(-13977),(-27955),(-52531),(-77107),(-101683),(-115660),(-129637)],#[152534,87705,73728,65536,60321,0,(-13977),(-22169)]],(-14),8191,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-972795),(-972326),(-970207),(-966618),(-966512),(-966332),(-952198),(-961956)],#[48477,(-7721),(-5994),(-3875),(-1391),(-1438),0,2257],#[978880,963854,966111,968230,972499,970137,972105,994294]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[2223614,2223765,2224702,2225171,2225171,2225033,2225970,2226439],#[55746,(-1406),(-937),0,151,151,331,1268],#[13925,(-1419),(-1268),(-331),138,138,0,23248]],(-21),2227861,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-30803),(-24576),(-12288),0,174,252416,(-36864),(-42301)],#[(-573925),(-561637),(-549349),(-543122),(-413577),0,(-579986),(-582385)]],(-7),(-572389),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,73728,132362,135255,110592,98304,122751],#[164427,201291,225867,250315,262603,262603,250315,287179]],(-21),362442,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-920073),(-918772),(-917590),(-914715),(-913534),(-912640),(-911051),(-908901)],#[31577,0,1907,18162,5645,6539,7721,10596],#[901492,902386,905261,906443,911937,908926,911076,916438]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[(-5289),(-5333),(-4926),(-4201),(-3475),(-3520),(-3520),(-3520)],#[16703,(-1813),(-1088),12137,45,0,0,681],#[(-1088),0,725,725,725,725,1406,7010]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-115832),(-140408),(-115832),(-100895),(-100895),0,(-155767),(-186324)],#[(-124574),(-109637),(-85061),0,(-109637),260020,(-97479),(-206618)]],(-7),(-222397),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-8123),16453,24576,24576,24576,36964,0,(-39854)],#[(-64521),(-64521),(-64521),(-56398),(-31822),0,(-56398),(-105550)]],(-9),(-36873),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-2762),(-4093),(-14333),(-9821),(-6084),4156,5813,0],#[5813,0,1657,16436,18882,20146,9906,8575]],(-14),5813,2^60⟩,⟨EasternCensus.owner75,true,#[#[841266,831026,841266,834504,834039,844279,834039,845341],#[(-9723),0,(-10240),0,(-465),(-7226),3014,(-7226)]],(-14),834039,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-5113),17415,(-2770),0,106,(-1877),20651,(-1877)],#[55426,(-20545),1983,0,106,2876,(-17309),70204]],(-14),106,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-753),26690,(-106),2301,2770,0,22528,0],#[59138,(-19758),2770,0,469,2876,(-19005),3523]],(-14),2770,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[44675,0,(-20480),795,4197,9882,3913,41363],#[(-24393),(-3913),(-9882),(-4197),0,20480,0,(-20480)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[32561,0,(-20480),0,(-12294),8186,1792,41113],#[(-48150),(-27670),(-34064),0,(-25878),(-5398),(-25878),(-12637)]],(-14),(-25878),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-4636),(-9311),(-21599),(-16026),(-12288),0,929,(-1406)],#[395608,393273,394203,411499,413944,415802,403514,398839]],(-14),394202,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-11561),727,(-11561),(-11557),731,(-8212),4076],#[(-15636),(-3348),(-12292),(-4),0,(-12288),134,(-11561)]],(-14),(-11561),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[(-18432),0,(-18432),0,(-18432),0,10771,45618],#[(-29203),(-10771),0,125408,0,18432,0,18432]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[1074,(-3878),(-22310),(-40742),(-59174),(-18432),0,(-18432)],#[18432,0,40742,59174,40742,22310,3878,(-1074)]],(-14),0,2^60⟩),(⟨EasternCensus.owner81,false,#[#[207625,9304,(-17656),(-34541),(-33905),(-5233),17025,14782],#[(-14782),(-17025),5233,33905,34541,17656,(-9304),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-982855),(-969859),(-998531),(-1019718),(-1014764),(-991728),(-968576),(-974274)],#[974274,968576,991728,1014764,1019718,998531,969859,982855]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[7551,(-7721),(-34750),(-59827),(-59191),(-18202),0,22333],#[(-22333),0,30648,59191,59827,34750,7721,(-7551)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1260256,1248676,1221276,1190556,1195510,1221023,1249959,1268837],#[(-18878),0,28936,54450,59403,28683,1283,(-10297)]],(-14),1249959,2^60⟩),(⟨EasternCensus.owner83,false,#[#[186865,170481,144729,128345,144729,409118,137920,88768],#[65536,49152,0,9575,25959,9575,(-6809),(-32561)]],(-14),154304,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-133602),(-117218),(-100834),(-17508),(-32768),(-16384),0,24850],#[(-32768),(-16384),0,66942,68066,84450,100834,117339]],(-14),(-16384),2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,115007,140500,251697,157466,492637,208903,513597,394426,1414065,166681,3118080,157465,2227200,823733,992820,1414064,1354323,(-734224),497340,841231,1414064,145409,4887552,438847,592194,814518,1456076,(-805809),6974464,1414064,1414069,464058,355356,2124800,6773760,32768,415151,446650,4849664,32768,5152768,32768,997739,3385344,311423,32768,7275520,208903,1414069,1414064,1414071,32768,1414066,531024,4963328,1414064,1414064,32768,8881152,32768,497398,1414067,1445741],#[0,2839849,1929421,0,1534670,1954153,2878761,0,0,0,887879,598494,599069,889284,1536668,0,1927083,890408,356527,131072,131072,356858,891827,1962777,1539082,600129,131072,0,0,131072,601412,1548402,1544999,600765,131072,0,0,131177,602578,1553095,0,895707,360404,131496,131964,361808,898048,0,0,1551590,898249,604381,610070,899655,1557808,2949034,0,2858340,1948380,1552584,1553162,1972644,0,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank14,bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539205112412732534
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,530⟩,⟨1,1,106⟩),(3,⟨1,1,424⟩,⟨1,1,0⟩),(4,⟨1,1,66⟩,⟨1,1,468⟩),(5,⟨1,1,1292⟩,⟨1,1,110⟩),(7,⟨1,1,12288⟩,⟨1,1,5690⟩),(8,⟨1,1,4096⟩,⟨1,1,4096⟩),(9,⟨1,1,1650⟩,⟨1,1,468⟩),(11,⟨1,1,1650⟩,⟨1,1,468⟩),(13,⟨1,1,1650⟩,⟨1,1,468⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m153,m153,m153,m153,m153,m153,m153,m153,m153,m153,m153,m2,m153,m117,m153,m153,m153,m153,m153,m154,m153,m153,m153,m4,m153,m153,m153,m153,m153,m5,m153,m153,m153,m153,m16,m7,m153,m153,m153,m89,m153,m87,m153,m153,m55,m153,m153,m10,m153,m153,m153,m153,m153,m153,m153,m9,m153,m153,m153,m12,m153,m153,m153,m153]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 530 #[0,(-1855),(-3710),(-5565),(-7420),(-9275),(-11130),(-12985),(-14840),(-16695),(-18550),(-20405),(-22260),(-24115),(-25970),(-27825),(-29680),(-31535),(-33390),(-35245),(-37100),(-38955),(-40810)]) (.straight 1 106 #[0,(-371),(-742),(-1113),(-1484),(-1855),(-2226),(-2597),(-2968),(-3339),(-3710),(-4081),(-4452),(-4823),(-5194),(-5565),(-5936),(-6307),(-6678),(-7049),(-7420),(-7791),(-8162)]) rfl rfl rfl EasternCensus.covers2,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 424 #[0,(-1484),(-2968),(-4452),(-5936),(-7420),(-8904),(-10388),(-11872),(-13356),(-14840),(-16324),(-17808),(-19292)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers6,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 66 #[0,(-231),(-462),(-693),(-924),(-1155),(-1386),(-1617),(-1848),(-2079)]) (.straight 1 468 #[0,(-1638),(-3276),(-4914),(-6552),(-8190),(-9828),(-11466),(-13104),(-14742)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1292 #[0,(-4522),(-9044),(-13566),(-18088),(-22610),(-27132),(-31654)]) (.straight 1 110 #[0,(-385),(-770),(-1155),(-1540),(-1925),(-2310),(-2695)]) rfl rfl rfl EasternCensus.covers30,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-2048),(-4096),(-6144),(-8192),(-9586),(-7671),(-5757),(-3842),(-1928),(-13),1902,3816,12014,20212]) (.tiny #[14057,12009,8278,6230,3341,452,(-2437),(-8581),(-10629),(-14360),(-13153),(-16042),(-22186),(-25075),0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 5690 #[0,(-19915),(-39830),(-59745),(-79660),(-99575)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1650 #[0,(-5775),(-11550),(-17325),(-23100),(-28875)]) (.straight 1 468 #[0,(-1638),(-3276),(-4914),(-6552),(-8190)]) rfl rfl rfl EasternCensus.covers51,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[(-438969),(-442640),(-446310),(-439869),(-443539),(-447210),(-435348),(-444439),(-448110),(-436247),(-445339),(-441243),(-437147),(-440818),(-442143)]) (.tiny #[463506,459476,461783,465879,460829,455780,458087,462182,458152,453103,457199,458486,454456,458552,466711]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1650 #[0,(-5775),(-11550),(-17325),(-23100),(-28875)]) (.straight 1 468 #[0,(-1638),(-3276),(-4914),(-6552),(-8190)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 1650 #[0,(-5775),(-11550),(-17325),(-23100)]) (.straight 1 468 #[0,(-1638),(-3276),(-4914),(-6552)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-33859),(-24940),(-16748),0,16748,33495,41687,49879,58798,66990,83738,108314,117233,125425,133617]) (.tiny #[52531,27955,13977,0,(-24576),(-49152),(-73728),(-87706),(-101683),(-115660),(-140236),(-164812),(-178790),(-192767),(-206744)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-924318),(-980516),(-980047),(-978320),(-976201),(-974233),(-974053),(-972326),(-970207),(-967950),(-967770),(-966332),(-964075),(-961956),(-959699)]) (.tiny #[2279360,2222208,2222359,2222828,2223765,2223765,2223627,2224096,2225033,2225184,2225184,2225364,2226301,2226770,2227707]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[(-888496),(-920073),(-918772),(-917590),(-915683),(-913534),(-912640),(-911051),(-909869),(-906995),(-906101),(-904919),(-903330),(-901180),(-898305)]) (.tiny #[11414,(-7102),(-7146),(-6739),(-6014),(-5289),(-5333),(-5333),(-5333),(-4608),(-3520),(-3520),(-3520),(-3520),(-2839)]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart835790be6c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8c781ba77f
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,15,0,62,0,0,40,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner2,false,(Array.replicate 22 #[(-3584),(-2560),(-1536),(-512),512,1536,2560,3584]),(-154),0,2^60⟩,⟨EasternCensus.owner2,true,(Array.replicate 22 #[(-714),(-510),(-306),(-102),102,306,510,714]),(-154),0,2^60⟩),(⟨EasternCensus.owner6,false,(Array.replicate 13 #[(-3584),(-2560),(-1536),(-512),512,1536,2560,3584]),(-73),(-9216),2^60⟩,⟨EasternCensus.owner6,true,(Array.replicate 13 #[(-714),(-510),(-306),(-102),102,306,510,714]),(-93),614,2^60⟩)),((⟨EasternCensus.owner15,false,(Array.replicate 9 #[105,75,45,15,(-15),(-45),(-75),(-105)]),(-72),(-135),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-714),(-510),(-306),(-102),102,306,510,714]),(-70),714,2^60⟩),(⟨EasternCensus.owner30,false,(Array.replicate 7 #[(-4501),(-3215),(-1929),(-643),643,1929,3215,4501]),(-58),5787,2^60⟩,⟨EasternCensus.owner30,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-48),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[27256,25050,20875,14731,12525,8350,4175,0],#[(-27256),(-31431),(-37575),(-39781),(-43956),(-48131),(-52306),(-54511)],#[22844,18669,18432,16384,120892,0,(-10240),(-24576)]],(-6),8192,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-20212),(-28657),(-34801),(-34518),1564,(-63459),(-77526),(-13050)],#[20212,6144,0,32781,(-14590),(-23035),(-37103),(-57598)],#[26981,20837,14693,146732,(-3993),(-18329),(-36761),0]],(-16),(-63371),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-40635),(-29025),(-17415),(-5805),5805,17415,29025,40635]),(-45),53781,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-7707),(-5505),(-3303),(-1101),1101,3303,5505,7707]),(-41),7041,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner51,false,(Array.replicate 5 #[(-5208),(-3720),(-2232),(-744),744,2232,3720,5208]),(-25),(-6648),2^60⟩,⟨EasternCensus.owner51,true,(Array.replicate 5 #[(-1498),(-1070),(-642),(-214),214,642,1070,1498]),(-49),4318,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[1042201,1039215,1046979,1043993,1048208,1052185,1049199,1045103],#[(-619034),0,(-614255),(-519086),(-613145),(-609049),(-612035),(-616131)],#[(-1110),(-4096),0,4096,4778,8874,5888,1792]],(-26),431957,2^60⟩,⟨EasternCensus.owner58,true,#[#[(-1411),0,4096,0,4302,5507,3777,(-319)],#[1411,(-325721),(-327451),(-326040),(-288639),(-326040),(-321944),(-75960)],#[0,4096,5507,10249,5507,6918,5188,1092]],(-14),(-321944),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5208),(-3720),(-2232),(-744),744,2232,3720,5208]),(-35),1816,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1498),(-1070),(-642),(-214),214,642,1070,1498]),(-35),2346,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5208),(-3720),(-2232),(-744),744,2232,3720,5208]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1498),(-1070),(-642),(-214),214,642,1070,1498]),(-28),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-90477),(-74093),(-65536),(-49152),(-24941),(-16384),0,8192],#[(-32768),(-16384),0,16384,32768,41325,57709,65901],#[(-54674),0,(-29733),85942,35803,293239,35803,43995]],(-28),19419,2^60⟩,⟨EasternCensus.owner68,true,#[#[32403,0,(-11826),(-23673),(-23673),(-109765),(-121591),(-133438)],#[0,(-32403),(-44229),(-56076),(-67902),(-142168),(-153994),(-165841)],#[105928,68805,56979,77212,0,(-40960),(-52786),(-77362)]],(-14),(-76997),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-8592),(-7585),(-5978),(-3377),(-2763),(-2122),18286,1459],#[52970,(-3581),(-1974),0,1608,2248,3855,64868],#[(-4221),(-3581),(-1974),0,2248,2248,3855,5463]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[1496286,1496286,1497262,1497569,1497876,1497876,1498851,1499158],#[1290651,1290651,1290958,1291934,1292241,1292241,1292548,1293523],#[15634,(-1897),(-1590),15617,(-307),(-307),0,975]],(-21),2792315,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-91059),(-66483),(-41907),(-29619),5495,224630,0,(-59760)],#[(-24576),0,24576,36864,36864,24576,0,(-30383)]],(-7),(-52659),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-36864),0,24576,36864,87903,49152,61440,61440],#[(-346446),(-309582),(-285006),(-272718),(-272718),(-260430),(-260430),(-248142)]],(-21),(-209742),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[103155,105367,106130,109740,110592,110592,117105,115200],#[25514,(-7437),(-5460),12972,14610,0,0,37412],#[(-852),0,3669,4608,10108,6584,9070,11046]],(-21),114347,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4664),(-3443),(-3443),(-1528),(-1528),(-2222),(-307),(-307)],#[18696,0,1915,1915,3830,3136,3136,27291],#[(-5522),488,(-4301),(-4301),0,0,(-3080),1640]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[5520,(-19056),(-22957),0,0,0,(-20452),(-63855)],#[79248,102206,102206,172044,73728,49152,0,(-29652)]],(-7),82320,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-26675),(-26675),(-26675),(-2099),0,1011,(-24454),(-34927)],#[(-26675),(-24576),0,0,0,25851,(-24576),(-20161)]],(-9),(-23603),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,(-5740),4500,7714,11727,21967,11727,1487],#[3013,(-7227),(-17467),(-1584),1025,0,10240,4500]],(-14),4500,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,1569,11809,6654,10528,20768,10528,4169],#[662468,656110,645870,656110,659983,654828,665068,666638]],(-14),666637,2^60⟩),(⟨EasternCensus.owner76,false,#[#[295087,23811,(-2396),(-614),0,(-962),21566,(-962)],#[54126,(-21566),962,0,614,6484,(-14948),66025]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-316116),(-285544),(-314618),(-312427),(-312222),(-314004),(-291476),0],#[79112,0,22528,20746,20951,23142,2112,87707]],(-14),(-291476),2^60⟩)),((⟨EasternCensus.owner77,false,#[#[59908,11596,19609,0,3806,24286,17727,69979],#[(-13921),6559,0,32440,35974,4677,12690,(-7790)]],(-14),24286,2^60⟩,⟨EasternCensus.owner77,true,#[#[45060,(-4930),0,(-17686),(-13180),7300,1147,55096],#[(-21627),(-1147),(-7300),13180,22224,0,4930,(-15550)]],(-14),0,2^60⟩),(⟨EasternCensus.owner78,false,#[#[16685,2349,(-9939),(-4013),0,12288,0,10901],#[(-12305),(-1404),(-13692),0,2609,163583,(-3754),(-16042)]],(-14),(-1405),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,1569,(-10719),(-21758),(-10613),1675,(-8119),4169],#[(-12288),0,(-9793),4543,13640,2600,(-9688),(-1831)]],(-14),(-8119),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[844965,826533,844965,826533,808101,826533,844965,863397],#[0,18432,36864,139817,36864,18432,36864,18432]],(-14),863397,2^60⟩,⟨EasternCensus.owner79,true,#[#[7235,0,(-25771),(-81067),(-62635),(-7339),11093,18453],#[(-7359),0,55296,73728,257235,73728,18432,3858]],(-14),11093,2^60⟩),(⟨EasternCensus.owner81,false,#[#[204793,7245,(-18670),(-37376),(-35738),(-13210),15462,11898],#[(-11898),(-15462),13210,35738,37376,18670,(-7245),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,11867,(-14109),(-35211),(-34802),(-6130),15003,8595],#[(-8595),(-15003),6130,34802,36606,14109,(-11867),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[1627125,1453539,1424796,1397898,1399536,1430256,1460976,1482769],#[0,21793,52513,83233,84871,57973,29230,11898]],(-14),1482769,2^60⟩,⟨EasternCensus.owner82,true,#[#[41514,28805,0,(-29909),(-28885),1283,31941,216045],#[(-8595),9573,40231,70398,71422,41514,12709,0]],(-14),41513,2^60⟩),(⟨EasternCensus.owner83,false,#[#[65536,88130,0,80486,65536,290892,0,(-49152)],#[114688,98304,49152,0,51572,65536,49152,0]],(-14),65536,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-142898),(-125826),(-109442),(-65536),(-16384),0,16384,0],#[0,(-16384),0,49152,93058,109442,126514,160346]],(-14),0,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114894,140494,249839,156940,473500,202155,510226,393230,1650149,165878,3118080,156662,2227200,821173,904352,1650153,1204402,289808,359529,932532,588080,(-169208),4887552,449061,601953,1650156,1389265,171315,6974464,1650150,1261896,462862,1650151,2124800,6773760,32768,409476,445454,4849664,32768,5152768,32768,1650158,3385344,328920,32768,7275520,202155,1134483,444643,1008873,32768,1650162,529758,4963328,504893,430551,32768,8881152,32768,529246,1650161,1499802],#[0,2856671,1928688,1534268,0,1943597,2870841,0,0,0,887736,599440,599848,889631,1537978,0,1928098,889858,357227,131072,131072,357844,892774,1954444,1540967,601898,131072,0,0,131072,605033,1550994,1547491,603536,131072,0,0,131684,607692,1556084,0,897150,361085,132300,132504,362308,901309,0,0,1554716,900294,611177,613379,902190,1568962,3002356,0,2846635,1953889,1553337,1557843,1963212,0,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank14,bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539205112412732526
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,1024⟩,⟨1,1,204⟩),(3,⟨1,1,1024⟩,⟨1,1,204⟩),(4,⟨1,1,(-30)⟩,⟨1,1,204⟩),(5,⟨1,1,1286⟩,⟨1,1,0⟩),(7,⟨1,1,11610⟩,⟨1,1,2202⟩),(8,⟨1,1,4096⟩,⟨1,1,4096⟩),(9,⟨1,1,1488⟩,⟨1,1,428⟩),(11,⟨1,1,1488⟩,⟨1,1,428⟩),(13,⟨1,1,1488⟩,⟨1,1,428⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m155,m155,m155,m155,m155,m155,m155,m155,m155,m155,m155,m2,m155,m117,m155,m155,m155,m155,m155,m156,m155,m155,m155,m4,m155,m155,m155,m155,m155,m5,m155,m155,m155,m155,m14,m7,m155,m155,m155,m89,m155,m87,m155,m155,m55,m155,m155,m10,m155,m155,m155,m155,m155,m155,m155,m9,m155,m155,m155,m12,m155,m155,m155,m155]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 1024 #[0,(-3584),(-7168),(-10752),(-14336),(-17920),(-21504),(-25088),(-28672),(-32256),(-35840),(-39424),(-43008),(-46592),(-50176),(-53760),(-57344),(-60928),(-64512),(-68096),(-71680),(-75264),(-78848)]) (.straight 1 204 #[0,(-714),(-1428),(-2142),(-2856),(-3570),(-4284),(-4998),(-5712),(-6426),(-7140),(-7854),(-8568),(-9282),(-9996),(-10710),(-11424),(-12138),(-12852),(-13566),(-14280),(-14994),(-15708)]) rfl rfl rfl EasternCensus.covers2,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1024 #[0,(-3584),(-7168),(-10752),(-14336),(-17920),(-21504),(-25088),(-28672),(-32256),(-35840),(-39424),(-43008),(-46592)]) (.straight 1 204 #[0,(-714),(-1428),(-2142),(-2856),(-3570),(-4284),(-4998),(-5712),(-6426),(-7140),(-7854),(-8568),(-9282)]) rfl rfl rfl EasternCensus.covers6,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-30) #[0,105,210,315,420,525,630,735,840,945]) (.straight 1 204 #[0,(-714),(-1428),(-2142),(-2856),(-3570),(-4284),(-4998),(-5712),(-6426)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1286 #[0,(-4501),(-9002),(-13503),(-18004),(-22505),(-27006),(-31507)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers30,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-4175),(-10319),(-12525),(-16700),(-22844),(-25050),(-29225),(-33400),(-37575),(-39781),(-43956),(-48131),(-52306),(-54511)]) (.tiny #[0,(-14068),(-22513),(-28657),(-34802),(-43247),(-57315),(-77810),(-86255),(-92399),(-92116),(-100562),(-121057),(-135124),(-70648)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 11610 #[0,(-40635),(-81270),(-121905),(-162540),(-203175)]) (.straight 1 2202 #[0,(-7707),(-15414),(-23121),(-30828),(-38535)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1488 #[0,(-5208),(-10416),(-15624),(-20832),(-26040)]) (.straight 1 428 #[0,(-1498),(-2996),(-4494),(-5992),(-7490)]) rfl rfl rfl EasternCensus.covers51,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[423167,420181,427945,424959,429056,426070,430165,426069,423084,430848,427862,431958,436054,433068,428972]) (.tiny #[0,(-327132),(-328862),(-327451),(-326040),(-327451),(-326040),(-321944),(-326040),(-327770),(-326359),(-322263),(-326359),(-322263),(-76279)]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1488 #[0,(-5208),(-10416),(-15624),(-20832),(-26040)]) (.straight 1 428 #[0,(-1498),(-2996),(-4494),(-5992),(-7490)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 1488 #[0,(-5208),(-10416),(-15624),(-20832)]) (.straight 1 428 #[0,(-1498),(-2996),(-4494),(-5992)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-123245),(-106861),(-98304),(-81920),(-65536),(-49152),(-32768),(-24576),(-8192),365,16749,40960,49517,65901,74093]) (.tiny #[32403,0,(-32403),(-44229),(-56076),(-109765),(-142168),(-153994),(-165841),(-177667),(-251933),(-263759),(-275606),(-287432),(-299279)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[44378,(-12173),(-11166),(-9559),(-7952),(-6344),(-5703),(-4096),(-2123),(-515),126,1733,3707,5314,66327]) (.tiny #[2786937,2786937,2786937,2787244,2788220,2788527,2788527,2788834,2789809,2790116,2790117,2790424,2791399,2791706,2792681]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[128669,95718,97695,98693,100670,103155,103155,105132,106130,109740,110592,110592,115200,115200,152612]) (.tiny #[14032,(-4664),(-3443),(-3443),(-1528),(-1528),(-2222),(-307),(-307),1608,914,914,2829,2829,26984]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart8c781ba77f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte6555dbc8f
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,40,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner2,false,(Array.replicate 22 #[(-1064),(-760),(-456),(-152),152,456,760,1064]),(-154),0,2^60⟩,⟨EasternCensus.owner2,true,(Array.replicate 22 #[(-210),(-150),(-90),(-30),30,90,150,210]),(-154),0,2^60⟩),(⟨EasternCensus.owner6,false,(Array.replicate 13 #[(-1659),(-1185),(-711),(-237),237,711,1185,1659]),(-73),(-3991),2^60⟩,⟨EasternCensus.owner6,true,(Array.replicate 13 #[(-217),(-155),(-93),(-31),31,93,155,217]),(-93),543,2^60⟩)),((⟨EasternCensus.owner15,false,(Array.replicate 9 #[(-112),(-80),(-48),(-16),16,48,80,112]),(-72),144,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-798),(-570),(-342),(-114),114,342,570,798]),(-70),798,2^60⟩),(⟨EasternCensus.owner27,false,(Array.replicate 8 #[(-1638),(-1170),(-702),(-234),234,702,1170,1638]),(-58),468,2^60⟩,⟨EasternCensus.owner27,true,(Array.replicate 8 #[(-560),(-400),(-240),(-80),80,240,400,560]),(-56),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[(-6144),(-12288),(-16543),(-22687),(-28831),(-34975),(-39231),(-45375)],#[6144,0,(-6144),(-10399),(-16543),246151,(-28831),(-34975)],#[(-87),164231,(-10486),(-16630),(-22774),(-28918),(-39158),0]],(-6),(-20726),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-16400),(-26656),(-32800),(-41000),(-49200),(-57400),(-67656),(-75856)],#[16400,8200,0,(-6144),(-14344),(-24600),(-34856),(-43056)],#[8200,0,(-6144),(-14344),(-24584),(-34840),(-43056),(-49200)]],(-16),(-67664),2^60⟩),(⟨EasternCensus.owner39,false,(Array.replicate 6 #[(-3696),(-2640),(-1584),(-528),528,1584,2640,3696]),(-45),2592,2^60⟩,⟨EasternCensus.owner39,true,(Array.replicate 6 #[(-1218),(-870),(-522),(-174),174,522,870,1218]),(-49),2580,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner51,false,(Array.replicate 5 #[(-7182),(-5130),(-3078),(-1026),1026,3078,5130,7182]),(-25),(-9750),2^60⟩,⟨EasternCensus.owner51,true,(Array.replicate 5 #[(-329),(-235),(-141),(-47),47,141,235,329]),(-49),2147,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[(-8761),(-7752),0,(-872),2017,3025,2153,(-62)],#[8761,9769,15641,425453,17658,18667,19675,15579],#[(-6818),(-7690),(-6682),(-3793),4096,8192,4096,0]],(-26),10914,2^60⟩,⟨EasternCensus.owner58,true,#[#[348720,350372,354468,350372,350406,354502,351213,352865],#[(-348720),(-347067),(-350356),(-346260),(-346227),(-350323),(-346227),(-344574)],#[0,4096,5749,5782,11736,5782,2493,21720]],(-14),4145,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-7182),(-5130),(-3078),(-1026),1026,3078,5130,7182]),(-35),1534,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-329),(-235),(-141),(-47),47,141,235,329]),(-35),2513,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-7182),(-5130),(-3078),(-1026),1026,3078,5130,7182]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-329),(-235),(-141),(-47),47,141,235,329]),(-28),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-40960),(-32768),(-24576),(-16384),(-8192),0,8192,16384],#[(-49152),(-40960),(-32768),(-24576),(-16384),(-8192),0,8192],#[(-16384),(-8192),0,84821,32768,24576,32768,40960]],(-28),8192,2^60⟩,⟨EasternCensus.owner68,true,#[#[34270,8192,0,(-10657),(-18849),(-76193),(-84385),(-95043)],#[(-34270),(-44927),(-53119),(-63777),(-67501),(-129313),(-137505),(-148162)],#[67923,18849,10657,0,(-24576),(-65536),(-73728),(-60245)]],(-14),(-102272),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-8979),(-7340),(-3647),(-304),0,240,3933,6754],#[52555,(-2226),0,3693,6514,6754,7580,68174],#[504501,505314,507561,512662,513719,513719,515578,518834]],(-21),515589,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-758),(-470),(-470),(-288),(-288),(-288),0,0],#[0,0,182,182,470,470,474,652],#[15810,0,288,15187,470,470,470,18938]],(-21),4278,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-40693),(-24576),0,12288,12288,0,(-24576),(-61440)],#[(-160706),(-136130),(-120013),0,5840,(-120013),(-144589),(-181453)]],(-7),(-146882),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,15615,52479,110243,118481,90366,102654,114942],#[(-98304),(-61440),(-36864),(-24576),(-12288),0,1023,37887]],(-21),91902,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-13667),(-10220),(-7830),(-5440),(-4608),(-2555),(-2555),2061],#[(-832),0,2390,7832,9059,9059,11111,45728],#[(-11111),(-9059),(-4443),(-2053),(-996),0,832,3222]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[110202,110394,110394,110319,110667,110676,111078,110869],#[31474,(-550),(-288),(-192),0,0,(-75),273],#[(-349),0,0,(-75),117,212,496,2779]],(-21),114851,2^60⟩),(⟨EasternCensus.owner74,false,#[#[17759,42335,49152,73728,73728,49152,0,(-73728)],#[(-544407),(-519831),(-513014),(-488438),(-413386),(-513014),(-460463),(-563762)]],(-7),(-467607),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),(-24576),0,24732,24576,11940,678,(-23889)],#[(-132290),(-144926),(-120350),0,(-95774),(-95774),(-120350),(-169502)]],(-9),(-117278),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[20480,10240,0,9573,11649,21662,11422,21662],#[(-10240),0,(-10240),(-195),1849,164441,1182,(-9058)]],(-14),11422,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-5377),(-6463),(-6587),(-16827),(-16700),(-6460),(-6097),0],#[(-6097),0,363,10603,10729,489,366,5699]],(-14),(-6098),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-709812),(-682828),(-709812),(-707889),(-707585),(-707669),(-679167),(-707669)],#[756896,685141,709970,707585,708034,716466,687284,709812]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[361721,80336,57927,58545,58639,58110,80638,58110],#[0,(-80638),(-58110),(-58639),(-58412),(-57822),(-80336),3134]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[42757,0,(-20480),(-26444),(-30673),(-10193),10287,30767],#[(-10287),10193,30673,51153,46924,40960,20480,0]],(-14),20480,2^60⟩,⟨EasternCensus.owner77,true,#[#[78297,39013,18533,0,94,20574,38992,80737],#[(-65138),(-44658),(-26241),0,(-5667),(-24199),(-44679),(-65159)]],(-14),(-5667),2^60⟩),(⟨EasternCensus.owner78,false,#[#[543,0,(-12288),0,2076,14364,2076,1952],#[(-1952),(-2076),(-14364),(-2043),0,12288,0,(-543)]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[1314,0,12288,0,354,41045,354,6690],#[0,6337,(-5951),8158,8284,(-5598),6690,13617]],(-14),6690,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[24792,0,(-43688),(-42460),(-40555),(-22123),6578,25010],#[(-711713),(-683013),(-664581),(-646149),(-644244),(-643016),(-661448),(-705136)]],(-14),(-686704),2^60⟩,⟨EasternCensus.owner79,true,#[#[185387,136600,118168,62930,118226,136658,143208,190758],#[175,(-61847),(-55296),159439,157428,0,(-55239),(-73671)]],(-14),81361,2^60⟩),(⟨EasternCensus.owner81,false,#[#[215893,21562,2781,(-16275),(-15522),6669,25223,233577],#[(-53895),(-25223),(-6669),15522,16275,0,(-21562),(-10119)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[203457,0,(-16239),(-38767),(-38480),(-15760),605,(-6608)],#[0,(-7213),9152,31871,32159,9631,(-6608),3134]],(-14),(-6609),2^60⟩)),((⟨EasternCensus.owner82,false,#[#[169755,0,(-24069),(-48536),(-47783),(-17400),3661,28752],#[(-52821),(-27730),(-6669),23714,24467,0,(-24069),(-37202)]],(-14),(-24069),2^60⟩,⟨EasternCensus.owner82,true,#[#[14229,(-605),(-19352),(-50072),(-49784),(-16365),0,17363],#[(-17363),0,19064,49784,50072,19352,605,(-14229)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[12659,(-3725),(-49152),0,16384,8614,(-7770),(-53198)],#[16384,0,(-45427),(-53198),(-4046),269861,(-4046),(-49473)]],(-14),(-36814),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-27759),(-11375),54161,54010,70394,86778,89666],#[0,2887,19271,35655,105508,101040,117424,101040]],(-14),89665,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114750,140438,252173,158355,442018,185403,517093,395644,958742,167365,3118080,158149,2227200,828876,928544,155180,1353241,290700,974733,1015274,589701,(-504246),4887552,456182,612418,958744,1441987,182704,6974464,176461,1293787,465276,364485,581780,6773760,32768,418464,447868,4849664,32768,5152768,32768,996011,3385344,958743,32768,7275520,185403,1122672,958745,1027681,32768,974736,534196,4963328,504668,420280,32768,8881152,32768,462309,974740,1424702],#[0,2830802,1925085,1530457,1530711,1927818,2857898,0,0,0,885999,598811,599099,886470,1533740,0,1922637,888543,356799,131072,131072,357279,889149,1945876,1540480,599742,131072,0,0,131072,600347,1544038,1542011,600496,131072,0,0,131252,601403,1548468,0,895951,360884,131602,131696,361166,896727,0,0,1545563,898629,602472,602820,899097,1552947,2914695,0,2836529,1947592,1548107,1548611,1950329,0,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank14,bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[5,7],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709535207,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539205112412732542
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,304⟩,⟨1,1,60⟩),(3,⟨1,1,474⟩,⟨1,1,62⟩),(4,⟨1,1,32⟩,⟨1,1,228⟩),(5,⟨1,1,468⟩,⟨1,1,160⟩),(7,⟨1,1,1056⟩,⟨1,1,348⟩),(8,⟨1,1,4096⟩,⟨1,1,4096⟩),(9,⟨1,1,2052⟩,⟨1,1,94⟩),(11,⟨1,1,2052⟩,⟨1,1,94⟩),(13,⟨1,1,2052⟩,⟨1,1,94⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=34 → s≠3 ∧ s≠4 ∧ s≠14) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠14 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h34
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m157,m157,m157,m157,m157,m157,m157,m157,m157,m157,m157,m2,m157,m117,m157,m157,m157,m157,m157,m158,m157,m157,m157,m4,m157,m157,m157,m157,m157,m5,m157,m157,m157,m157,m159,m7,m157,m157,m157,m89,m157,m87,m157,m157,m55,m157,m157,m10,m157,m157,m157,m157,m157,m157,m157,m9,m157,m157,m157,m12,m157,m157,m157,m157]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 304 #[0,(-1064),(-2128),(-3192),(-4256),(-5320),(-6384),(-7448),(-8512),(-9576),(-10640),(-11704),(-12768),(-13832),(-14896),(-15960),(-17024),(-18088),(-19152),(-20216),(-21280),(-22344),(-23408)]) (.straight 1 60 #[0,(-210),(-420),(-630),(-840),(-1050),(-1260),(-1470),(-1680),(-1890),(-2100),(-2310),(-2520),(-2730),(-2940),(-3150),(-3360),(-3570),(-3780),(-3990),(-4200),(-4410),(-4620)]) rfl rfl rfl EasternCensus.covers2,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 474 #[0,(-1659),(-3318),(-4977),(-6636),(-8295),(-9954),(-11613),(-13272),(-14931),(-16590),(-18249),(-19908),(-21567)]) (.straight 1 62 #[0,(-217),(-434),(-651),(-868),(-1085),(-1302),(-1519),(-1736),(-1953),(-2170),(-2387),(-2604),(-2821)]) rfl rfl rfl EasternCensus.covers6,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 32 #[0,(-112),(-224),(-336),(-448),(-560),(-672),(-784),(-896),(-1008)]) (.straight 1 228 #[0,(-798),(-1596),(-2394),(-3192),(-3990),(-4788),(-5586),(-6384),(-7182)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 468 #[0,(-1638),(-3276),(-4914),(-6552),(-8190),(-9828),(-11466),(-13104)]) (.straight 1 160 #[0,(-560),(-1120),(-1680),(-2240),(-2800),(-3360),(-3920),(-4480)]) rfl rfl rfl EasternCensus.covers27,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-6144),(-12288),(-18432),(-22687),(-28831),(-34975),(-41119),(-47263),(-51519),(-57662),(-63806),(-69950),(-74206),(-80350)]) (.tiny #[0,(-10256),(-18456),(-26656),(-32800),(-41000),(-51256),(-61512),(-69712),(-75856),(-84056),(-92256),(-102512),(-110712),(-118912)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 1056 #[0,(-3696),(-7392),(-11088),(-14784),(-18480),(-22176)]) (.straight 1 348 #[0,(-1218),(-2436),(-3654),(-4872),(-6090),(-7308)]) rfl rfl rfl EasternCensus.covers39,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 2052 #[0,(-7182),(-14364),(-21546),(-28728),(-35910)]) (.straight 1 94 #[0,(-329),(-658),(-987),(-1316),(-1645)]) rfl rfl rfl EasternCensus.covers51,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[0,1008,2017,7889,8897,9906,10914,6818,7827,15579,14707,17596,18604,17732,15517]) (.tiny #[0,1652,(-1636),16,1686,(-1603),49,4145,49,83,4179,890,2542,6638,8291]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 2052 #[0,(-7182),(-14364),(-21546),(-28728),(-35910)]) (.straight 1 94 #[0,(-329),(-658),(-987),(-1316),(-1645)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 2052 #[0,(-7182),(-14364),(-21546),(-28728)]) (.straight 1 94 #[0,(-329),(-658),(-987),(-1316)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.straight 1 8192 #[0,(-40960),(-90112),(-106496)]) (.tiny #[0,(-26078),(-36735),(-44927),(-55585),(-110463),(-121121),(-129313),(-139970),(-148162),(-205506),(-213698),(-224356),(-232548),(-243205)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[43576,(-11205),(-9566),(-7340),(-3647),(-2226),(-1986),240,3933,6754,6994,7820,11513,14334,74928]) (.tiny #[(-758),(-758),(-576),(-576),(-288),(-288),(-288),(-106),(-106),182,182,186,364,474,652]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[(-14499),(-13667),(-11277),(-7830),(-5440),(-4608),(-3387),(-2555),(-165),4451,6503,6504,8556,13172,47789]) (.tiny #[141676,109652,109844,109844,109769,110031,110126,110319,110319,110244,110592,110601,110869,110794,111142]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharte6555dbc8f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart74c0da4992
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-83),512,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[8470,6050,3630,1210,(-1210),(-3630),(-6050),(-8470)]),(-93),5352,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-62),0,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-10101),(-7215),(-4329),(-1443),1443,4329,7215,10101]),(-56),(-10939),2^60⟩)),((⟨EasternCensus.owner25,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-68),0,2^60⟩,⟨EasternCensus.owner25,true,(Array.replicate 9 #[16940,12100,7260,2420,(-2420),(-7260),(-12100),(-16940)]),(-56),16196,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-7354),(-9402),(-11450),(-13498),0,(-17594),(-19642),(-4515)],#[0,(-6144),(-8192),(-10240),(-12288),(-14336),(-16384),(-18432)],#[43008,40960,38912,36864,30720,24576,14336,0]],(-6),25414,2^60⟩,⟨EasternCensus.owner34,true,#[#[25600,23552,17408,13824,11776,6912,2048,0],#[(-88832),(-93696),(-95744),(-99328),(-104192),(-107520),(-111104),(-117248)],#[(-578420),(-588660),(-590708),(-595572),(-600436),(-602484),(-606068),(-604020)]],(-16),(-680308),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[5866,4190,2514,838,(-838),(-2514),(-4190),(-5866)]),(-30),(-1676),2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[43008,30720,18432,6144,(-6144),(-18432),(-30720),(-43008)]),(-14),77824,2^60⟩),(⟨EasternCensus.owner58,false,#[#[(-2932),1350,0,(-1350),2746,4143,47,(-2932)],#[(-2979),(-4329),(-5679),413137,(-2746),(-4282),0,(-11357)],#[31511,27415,28812,48128,31558,30394,34490,30394]],(-26),20201,2^60⟩,⟨EasternCensus.owner58,true,#[#[566458,562921,573254,563479,563479,567575,564038,557801],#[2979,2979,(-6796),3537,0,(-6237),(-2141),(-5679)],#[2979,7075,7075,38447,7633,4096,0,(-4096)]],(-14),563758,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[0,(-8192),0,(-8192),(-8192),0,(-8192),0],#[(-12009),0,(-13684),(-5492),(-5492),(-13684),75031,(-13684)]],(-14),(-13684),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-2700),0,8192,0,2420,12102,20294,17873],#[(-283695),(-286115),(-276433),(-196655),(-265821),(-274013),(-265821),(-216017)]],(-14),(-265822),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-161978),(-137402),(-107985),(-78569),(-9868),(-24576),0,8192],#[(-137402),(-112826),(-83409),(-42636),(-24576),0,24576,32768],#[(-94580),(-70004),(-40588),0,47290,42822,67398,75590]],(-28),(-53621),2^60⟩,⟨EasternCensus.owner68,true,#[#[256745,248553,240361,232169,223977,215785,207593,199401],#[(-142057),(-150249),(-158441),(-166633),(-174825),(-183017),(-191209),(-199401)],#[24576,16384,8192,0,(-8192),(-16384),(-24576),(-32768)]],(-14),81920,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[57530,0,0,0,0,0,0,57530],#[15639,0,0,0,0,0,0,15639]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-42543),(-42543),(-44032),(-44032),(-44032),(-44032),(-45521),(-45521)],#[42543,(-43008),(-37236),(-43008),(-43008),(-44497),(-44497),0],#[35468,1489,1489,1489,1489,0,0,9868]],(-21),(-82944),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-24576),0,24576,36864,36864,24576,0,(-36864)],#[(-169053),(-144477),(-119901),0,(-107613),(-119901),(-144477),(-181341)]],(-7),(-130653),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-59508),(-73728),(-36864),(-12288),0,0,2700,2700],#[(-74752),(-39564),(-14988),(-2700),(-2700),0,0,36864]],(-21),1536,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[799511,774004,774004,774004,774004,774004,774004,799511],#[0,0,0,0,0,0,0,0]],(-21),778612,2^60⟩,⟨EasternCensus.owner72,true,#[#[1033635,980852,980852,978432,978432,973591,971171,971171],#[42543,(-10240),(-12660),(-6144),(-15081),(-19921),(-19921),0],#[680076,668998,664157,664157,661737,661737,661737,654476]],(-21),1627275,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-41891),(-17315),0,24576,24576,0,(-49152),(-41891)],#[(-24576),0,17315,68515,41891,17315,101748,(-24576)]],(-7),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-23552),(-24576),0,24576,24576,24576,0,(-49152)],#[(-23552),(-23552),1024,122973,120553,24576,0,20201]],(-9),4096,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[576745,569204,579444,569204,569204,592198,568367,576745],#[1862,10240,0,9402,9402,(-838),9402,1862]],(-14),578606,2^60⟩,⟨EasternCensus.owner75,true,#[#[42543,32303,22063,11823,6982,6330,9681,0],#[5027,(-5585),(-2234),0,(-7727),(-17967),(-28207),(-38447)]],(-14),4096,2^60⟩),(⟨EasternCensus.owner76,false,#[#[1063238,1040710,1012038,1018740,1018740,1012038,1034566,1319424],#[0,(-82106),(-59578),(-66281),(-66281),(-59578),(-82106),(-110778)]],(-14),952459,2^60⟩,⟨EasternCensus.owner76,true,#[#[335407,22528,0,6703,6703,0,22528,292864],#[(-45056),(-22528),7261,(-6703),(-6703),0,(-22528),45056]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[757155,736675,716195,695715,712285,716195,736675,757155],#[(-40960),(-20480),0,3910,20480,0,(-20480),(-39843)]],(-14),716195,2^60⟩,⟨EasternCensus.owner77,true,#[#[61719,6656,0,8192,8192,7261,32582,53062],#[(-25321),0,20480,19549,19549,27741,21085,605]],(-14),27741,2^60⟩),(⟨EasternCensus.owner78,false,#[#[12288,0,12288,0,0,12288,0,12288],#[0,12288,0,12288,12288,0,12288,0]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[35468,24390,12288,0,(-4841),(-1303),(-13591),(-7075)],#[153879,160396,148108,154810,147084,134516,122415,111616]],(-14),146804,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[39377,(-18432),(-36864),(-18432),0,0,9775,39377],#[(-28207),(-9775),0,0,18432,36864,18432,0]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[372876,354444,336012,317580,299148,332102,350534,347276],#[7168,3910,36864,213481,36864,18432,0,(-18432)]],(-14),354444,2^60⟩),(⟨EasternCensus.owner81,false,#[#[1178577,973591,959814,931142,931142,949015,973591,1002263],#[719825,748497,773073,790947,790947,762275,748497,756876]],(-14),1722088,2^60⟩,⟨EasternCensus.owner81,true,#[#[42543,36399,11823,(-6051),(-6051),7727,36399,7727],#[0,(-36399),(-7727),6051,6051,(-11823),(-36399),(-42543)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[1170479,990068,971636,940916,940916,971636,990068,1020788],#[(-30720),0,18432,49152,49152,18432,0,(-16198)]],(-14),990068,2^60⟩,⟨EasternCensus.owner82,true,#[#[208431,0,(-23087),(-49152),(-49152),(-18432),0,(-11823)],#[42543,30720,49152,79872,79872,53807,30720,0]],(-14),30720,2^60⟩),(⟨EasternCensus.owner83,false,#[#[47290,30906,0,(-16384),(-32768),(-78383),(-94767),(-111151)],#[32768,16384,0,(-16384),(-61999),(-78383),(-94767),(-125673)]],(-14),(-78383),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-22528),0,16384,92346,105100,63860,100911,117295],#[(-140009),(-102959),(-86575),(-10612),(-55482),(-39098),(-16570),0]],(-14),(-22715),2^60⟩)))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],7,7⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,143918,257071,162908,484073,183296,509348,389026,1164148,164864,3118080,155648,2227200,835212,1164148,111616,1164149,1164148,1291498,945896,1164149,1164149,4887552,1164150,613469,1164150,1444074,1164149,6974464,1164148,1164150,458658,313344,578001,6773760,32768,1164148,441250,4849664,32768,5152768,32768,985601,1167778,240919,32768,7275520,183296,1164148,442739,1164148,32768,1164149,526801,4963328,1164148,1164148,32768,8881152,32768,516096,1596789,1256124],#[0,2875111,1949602,1549219,1544379,1944297,2881257,0,2896801,0,902796,602112,602112,895536,1539540,0,1949230,909311,360448,131072,131072,360448,895535,1966081,1572399,602112,131072,0,0,131072,602112,1529859,1572399,602112,131072,0,0,131072,602112,1529859,1949230,905216,360448,131072,131072,360448,895535,0,0,1561321,902796,602112,602112,895536,1545309,0,0,2869805,1949602,1549219,1544379,1944297,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank7,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank9,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank28,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3],#[5,10],#[],#[],#[],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,18],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[],#[],#[],#[],#[4,22],#[3,5,15],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,26],#[],#[3,6,18,27],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4503177414905396606
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,0⟩,⟨1,1,(-2420)⟩),(4,⟨1,1,0⟩,⟨1,1,2886⟩),(5,⟨1,1,0⟩,⟨1,1,(-4840)⟩),(8,⟨1,1,(-1676)⟩,⟨1,1,(-12288)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m200,m200,m200,m200,m200,m200,m200,m200,m200,m200,m200,m2,m200,m117,m200,m200,m200,m200,m200,m200,m200,m200,m200,m4,m200,m200,m200,m200,m200,m5,m200,m200,m200,m200,m200,m7,m200,m200,m200,m89,m200,m87,m200,m200,m200,m200,m200,m10,m200,m200,m200,m200,m200,m200,m200,m8,m200,m200,m200,m12,m200,m200,m200,m200]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.straight 1 (-2420) #[0,8470,16940,25410,33880,42350,50820,59290,67760,76230,84700,93170,101640,110110,118580]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 2886 #[0,(-10101),(-20202),(-30303),(-40404),(-50505),(-60606),(-70707),(-80808),(-90909)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 (-4840) #[0,16940,33880,50820,67760,84700,101640,118580,135520,152460]) rfl rfl rfl EasternCensus.covers25,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-7354),(-13498),(-15546),(-17594),(-19642),(-21690),(-23738),(-25786),(-27834),(-29882),(-31930),(-33978),(-36026),(-38074),(-22947)]) (.tiny #[(-63232),(-68096),(-71424),(-76288),(-79872),(-81920),(-86784),(-91648),(-93696),(-99840),(-103424),(-105472),(-110336),(-115200),(-117248)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 (-1676) #[0,5866,11732,17598,23464]) (.straight 1 (-12288) #[0,43008,86016,129024,172032]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-5911),(-7261),(-8611),(-4329),(-5679),(-7214),(-2933),(-14289),(-10007),(-11357),(-12707),(-8611),(-7214),(-11310),(-14289)]) (.tiny #[569437,565900,559662,556125,566458,556683,556683,560779,557242,551005,557800,557800,551564,555660,552122]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[(-299380),(-274804),(-250228),(-220811),(-191395),(-161978),(-137402),(-129210),(-104634),(-75217),(-45801),(-16384),8192,32768,40960]) (.straight 1 (-8192) #[0,256745,114688,139264]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0]) (.tiny #[0,(-85551),(-85551),(-87040),(-87040),(-87040),(-87040),(-88529),(-88529),(-88529),(-88529),(-90018),(-90018),(-90018),(-45521)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,0,774004,774004]) (.tiny #[1076178,1023395,970612,968192,968192,965771,960931,960931,958511,958510,953670,951250,951250,951250,971171]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart74c0da4992
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8462ca55c1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[0,(-10240),(-14336),(-18432),(-18432),(-32768),(-39936),(-47104)],#[0,(-7168),(-14336),(-18432),(-22528),(-29696),(-36864),(-47104)],#[59392,57344,55296,49152,202069,24576,14336,0]],(-6),32768,2^60⟩,⟨EasternCensus.owner34,true,#[#[46421,38912,32768,25259,17749,32768,0,46421],#[(-46421),(-53931),(-60075),(-67584),(-75093),(-85333),(-92843),(-100352)],#[(-334507),(-342016),(-348160),(-354304),(-360448),(-370688),(-380928),(-388437)]],(-16),(-401409),2^60⟩),(⟨EasternCensus.owner58,false,#[#[0,4096,4096,0,0,8192,4096,0],#[8192,12288,4096,436224,337920,8192,4096,0],#[0,0,4096,8192,4096,0,4096,0]],(-26),4096,2^60⟩,⟨EasternCensus.owner58,true,#[#[824320,824320,828416,824320,824320,828416,824320,824320],#[(-824320),(-824320),(-828416),(-781312),(-824320),(-828416),(-824320),(-824320)],#[(-4096),0,0,40277,40277,0,(-4096),(-4096)]],(-14),(-4096),2^60⟩)),((⟨EasternCensus.owner66,false,#[#[30720,24576,18432,0,131072,0,(-18432),(-24576)],#[(-104448),(-110592),(-129024),0,(-129024),(-147456),(-153600),(-159744)]],(-12),(-122880),2^60⟩,⟨EasternCensus.owner66,true,#[#[(-43008),(-49152),(-55296),(-24576),45056,0,6144,0],#[38912,(-61440),(-55296),(-24576),256000,0,(-6144),(-12288)]],(-14),(-55296),2^60⟩),(⟨EasternCensus.owner67,false,#[#[613717,598357,590165,578560,578560,591189,599381,613717],#[(-27989),(-20821),(-8192),0,0,(-8192),(-19797),(-27989)]],(-14),578560,2^60⟩,⟨EasternCensus.owner67,true,#[#[15360,4779,(-11605),(-19797),(-19797),(-11605),0,15360],#[(-11605),0,8192,79872,79872,8192,0,(-16384)]],(-14),(-3413),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-114688),(-98304),(-81920),(-65536),(-49152),(-32768),(-16384),0],#[(-16384),0,16384,32768,49152,65536,81920,98304],#[0,16384,32768,49152,65536,81920,98304,114688]],(-28),90112,2^60⟩,⟨EasternCensus.owner68,true,#[#[8192,0,(-24576),(-32768),(-49152),(-73728),(-81920),(-106496)],#[114688,106496,81920,73728,57344,32768,24576,0],#[(-47104),(-55296),(-79872),0,(-104448),(-129024),(-137216),(-161792)]],(-14),(-38912),2^60⟩),(⟨EasternCensus.owner70,false,#[#[58709,58709,58709,58709,58709,58709,58709,58709],#[0,(-62805),(-62805),(-62805),(-62805),(-62805),(-62805),0],#[21845,0,0,21504,21504,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[62805,0,0,0,0,0,0,0],#[982016,981675,981675,981675,981675,981675,981675,982016]],(-21),985771,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-36864),(-12288),0,12288,12288,0,(-24576),(-61440)],#[(-49152),(-36864),(-12288),0,0,109227,(-36864),(-73728)]],(-7),(-35328),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-96939),(-60075),(-35499),23211,(-23211),(-23211),(-12288),0],#[(-61440),(-24576),0,12288,24576,35499,35499,35499]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[1242795,1242795,1242795,1242795,1242795,1242795,1242795,1242795],#[1041408,1016491,1016491,1029803,1029803,1016491,1016491,1041408],#[0,0,0,0,0,0,2731,0]],(-21),2263894,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[24917,0,0,0,13312,0,0,0],#[0,2731,0,0,0,0,2731,0]],(-21),4608,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-45397),0,24576,34475,34475,28331,(-4437),(-45397)],#[(-55296),(-45397),0,24576,100352,8192,(-49152),(-55296)]],(-7),(-17749),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-49152),0,24576,30720,30720,14336,(-10240),(-49152)],#[16384,0,6144,172032,79872,79872,57344,16384]],(-9),33792,2^60⟩),(⟨EasternCensus.owner75,false,#[#[860160,849920,860160,849920,849920,860160,865621,860160],#[0,(-5461),0,10240,10240,0,10240,0]],(-14),860160,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-5461),0,(-10240),(-10240),0,(-10240),0],#[(-10240),0,(-10240),0,0,(-10240),(-4779),(-10240)]],(-14),(-10240),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[(-1174528),(-1152000),(-1174528),(-1182720),(-1182720),(-1174528),(-1145856),(-1174528)],#[1238357,1152000,1189888,1182720,1182720,1189888,1152000,1238357]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[63829,86357,63829,55637,55637,63829,92501,63829],#[0,(-86357),(-63829),(-55637),(-55637),(-48469),(-86357),0]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[40960,20480,0,(-20480),0,0,20480,40960],#[0,20480,40960,40960,61440,40960,20480,0]],(-14),40960,2^60⟩,⟨EasternCensus.owner77,true,#[#[1029120,988843,978603,988160,988160,978603,999083,1029120],#[240640,261120,281600,272043,272043,281600,271360,250880]],(-14),1260203,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[12288,0,12288,0,0,25259,0,12288],#[(-12288),0,(-12288),0,0,(-12288),0,(-12288)]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[824320,834560,824320,812032,812032,859819,812032,824320],#[(-12288),0,(-12288),2048,0,(-12288),(-22528),(-10240)]],(-14),812032,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-18432),0,(-4779),(-23211),(-23211),(-12971),5461,23893],#[(-98987),(-80555),0,(-51883),(-51883),(-70315),(-75093),(-56661)]],(-14),(-75094),2^60⟩,⟨EasternCensus.owner79,true,#[#[642731,624299,605867,550571,595627,601088,619520,642731],#[(-68949),(-50517),(-32085),154283,148139,0,(-55296),(-73728)]],(-14),569003,2^60⟩)),((⟨EasternCensus.owner80,false,#[#[(-45056),(-57344),(-45056),69632,(-61440),(-24576),(-12288),0],#[(-530432),(-518144),(-481280),(-468992),(-481280),(-485376),(-473088),(-485376)]],(-14),(-530432),2^60⟩,⟨EasternCensus.owner80,true,#[#[0,12288,24576,12288,0,(-36864),(-26624),(-38912)],#[51200,38912,49152,36864,0,(-12288),0,12288]],(-14),12288,2^60⟩),(⟨EasternCensus.owner81,false,#[#[1262933,1275563,1246891,1229483,1229483,1246891,1275563,1262933],#[0,(-12629),16043,33451,33451,16043,(-12629),0]],(-14),1262933,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-12629),0,(-28672),(-46080),(-46080),(-28672),0,(-12629)],#[995669,983040,1011712,1029120,1029120,1011712,983040,995669]],(-14),983040,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[11947,0,(-30720),(-56320),(-56320),(-30720),0,11947],#[(-68267),(-56320),(-25600),0,0,(-25600),(-56320),(-68267)]],(-14),(-56320),2^60⟩,⟨EasternCensus.owner82,true,#[#[(-977920),(-989867),(-1015467),(-1046187),(-1046187),(-1020587),(-989867),(-959147)],#[959147,989867,1020587,1046187,1046187,1015467,989867,977920]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[32768,16384,0,47104,0,(-49152),(-65536),(-81920)],#[98304,81920,65536,49152,0,16384,0,(-16384)]],(-14),16384,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-81920),(-65536),(-49152),22528,38912,0,16384,32768],#[(-114688),(-98304),(-81920),(-98304),6144,(-32768),(-16384),0]],(-14),(-81920),2^60⟩))
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,503808,183296,499371,392192,1426091,164864,3118080,155648,2227200,1426091,882347,214357,1160534,1426091,484011,945494,1426091,(-973483),4887552,1426091,1426091,1426091,1426091,1426091,6974464,(-822955),1431211,461824,294571,576171,6773760,32768,1426091,444416,4849664,32768,5152768,32768,985771,1421654,1426091,32768,7275520,183296,1426091,1426091,1001131,32768,1426092,524971,1426091,499372,1426091,32768,8881152,32768,1426091,1614507,1318571],#[0,2879829,1943893,1548629,1548629,1943893,2896213,0,2865152,0,896000,602112,602112,896000,1553066,0,1943893,896000,360448,131072,131072,360448,896000,1961642,1548629,602112,131072,0,0,131072,602112,1548629,1548629,602112,131072,0,0,131072,602112,1548629,1943893,896000,360448,131072,131072,360448,896000,0,0,1558869,896000,602112,602112,896000,1554090,2861397,0,2869589,1943893,1548629,1548629,1943893,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,bank8,bank9,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank20,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank24,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[],#[10],#[],#[],#[],#[],#[15],#[16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18410715276690587391,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924360574
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= []
theorem extraOK:∀i s:Cell,(i=55 → s≠8 ∧ s≠55) → chart.extra i s=true:=by
 have blocked55:∀s:Cell,s≠8 ∧ s≠55 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h55
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m201,m201,m201,m201,m201,m201,m201,m201,m201,m201,m201,m2,m201,m117,m201,m201,m201,m201,m201,m201,m201,m201,m201,m4,m201,m201,m201,m201,m201,m5,m201,m201,m201,m201,m201,m7,m201,m201,m201,m89,m201,m87,m201,m201,m201,m201,m201,m10,m201,m201,m201,m201,m201,m201,m201,m202,m201,m201,m201,m12,m201,m201,m201,m201]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[0,(-10240),(-17408),(-24576),(-28672),(-32768),(-39936),(-47104),(-57344),(-61440),(-65536),(-69632),(-79872),(-87040),(-94208)]) (.tiny #[0,(-7510),(-15019),(-21163),(-28672),(-38912),(-46422),(-53931),(-61440),(-67584),(-75094),(-85333),(-92843),(-100352),(-53931)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.ordinary 8 bank8,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[8192,12288,4096,8192,8192,4096,4096,0,4096,4096,0,0,8192,4096,0]) (.tiny #[0,0,(-4096),(-4096),0,(-4096),(-4096),0,(-4096),(-4096),0,(-4096),(-4096),0,0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 16384 #[0,(-114688),(-131072),(-131072)]) (.tiny #[122880,114688,90112,81920,57344,40960,32768,8192,0,(-24576),(-40960),(-49152),(-73728),(-81920),(-106496)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,58709,(-4096),(-4096)]) (.straight 1 0 #[0,0,0,981675]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,1242795,2259286,2259286]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart8462ca55c1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1123fe1b20
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[62929,52689,47960,45912,41183,35039,52689,65610],#[(-25432),(-27480),(-32209),(-36938),0,(-53322),(-63562),(-65610)],#[52466,47737,47104,242483,38912,28672,14336,0]],(-6),70265,2^60⟩,⟨EasternCensus.owner34,true,#[#[374170,368026,363297,358568,352424,347695,342966,338237],#[(-374170),(-378899),(-385043),(-389772),(-394501),(-399230),(-403959),(-410103)],#[19065,4729,0,(-4729),165125,(-15602),(-20331),(-26475)]],(-16),(-35300),2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-42),0,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-42),34816,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-651),(-465),(-279),(-93),93,279,465,651]),(-35),792,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-651),(-465),(-279),(-93),93,279,465,651]),(-49),2094,2^60⟩),(⟨EasternCensus.owner67,false,#[#[9216,1024,(-7168),(-14336),(-14336),0,1024,9216],#[(-8192),0,7168,91043,90857,8192,0,(-8192)]],(-14),1024,2^60⟩,⟨EasternCensus.owner67,true,#[#[31744,23552,16384,8192,0,8192,16384,31744],#[(-8192),0,8192,89740,8192,0,(-7168),(-15360)]],(-14),16384,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[14336,21504,28672,48128,43008,50176,57344,64512],#[(-14336),(-7168),0,79872,68608,21504,28672,35840],#[(-50176),(-43008),(-35840),44032,32768,(-14336),(-7168),0]],(-28),50176,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-16142),(-30478),(-55054),(-69390),(-81678),(-118542),(-132878),(-102158)],#[141312,126976,102400,88064,63488,38912,24576,0],#[(-366350),(-380686),(-405262),(-413454),(-438030),(-468750),(-483086),(-507662)]],(-14),(-388636),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-4096),8192,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,0,0,0,0],#[24576,0,0,0,0,0,0,24576]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,65536],#[24576,0,0,0,0,0,0,24576]],(-21),4096,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-24576),0,12288,61701,24576,12288,(-12288),(-49152)],#[(-1015231),(-1002943),(-978367),(-966079),(-966079),(-978367),(-1002943),(-1039807)]],(-7),(-989119),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,16384,40960,53248,101246,40960,16384,40960],#[(-89200),(-61440),(-36864),151608,0,0,(-12288),(-36864)]],(-21),17920,2^60⟩),(⟨EasternCensus.owner72,false,#[#[682226,682226,682226,682226,682226,682226,682226,682226],#[0,0,0,12288,12288,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),686834,2^60⟩,⟨EasternCensus.owner72,true,#[#[28672,28672,28672,28672,28672,28672,28672,28672],#[(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[398578,398578,398578,398578,398578,398578,398578,398578]],(-21),403186,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[(-98304),(-31930),(-16384),40774,0,(-16384),(-32768),(-65536)],#[(-1094414),(-867272),(-1012494),(-879560),(-996110),(-1012494),(-1045262),(-1061646)]],(-21),(-1059598),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-55482),(-6330),26438,42822,42822,42822,26438,0],#[(-49152),0,32768,49152,225280,32768,6330,6330]],(-21),51200,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-73728),(-31185),(-6609),0,0,(-24576),(-73728),(-73728)],#[0,6609,49152,73728,73728,49152,0,(-1303)]],(-7),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),0,24576,49152,49152,31185,6609,(-24576)],#[(-55761),(-73728),(-49152),(-24576),92346,0,(-24576),(-73728)]],(-9),(-21504),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[321778,321778,346354,321778,321778,332018,321778,321778],#[(-87822),(-87822),(-98062),(-87822),(-87822),(-98062),(-87822),(-87822)]],(-14),233956,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,0,10240,0,0,10240,0,0],#[0,0,(-10240),0,0,(-10240),0,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-51200),(-28672),(-51200),(-43008),(-43008),(-51200),(-22528),0],#[0,28672,51200,43008,43008,51200,28672,118784]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[1107186,820466,791794,799986,799986,791794,814322,791794],#[67584,(-22528),0,(-8192),(-8192),0,(-22528),(-51200)]],(-14),791794,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[40960,20480,0,12288,12288,0,20480,73728],#[0,20480,40960,71680,28672,40960,20480,0]],(-14),40960,2^60⟩,⟨EasternCensus.owner77,true,#[#[488690,468210,447730,427250,427250,447730,468210,488690],#[0,20480,40960,61440,61440,40960,20480,0]],(-14),488690,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-9216),0,(-12288),(-12288),22528,(-12288),0],#[(-127758),(-115470),(-127758),(-115470),(-115470),(-127758),(-118542),(-127758)]],(-14),(-127758),2^60⟩,⟨EasternCensus.owner78,true,#[#[306418,306418,338162,296178,296178,308466,296178,308466],#[0,12288,0,12288,14336,0,2048,2048]],(-14),308466,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-14019),4413,0,18432,18246,24855,43287,61719],#[(-61719),(-43287),(-24855),(-18246),(-18432),0,(-4413),14019]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[73728,55296,36864,18432,0,28765,47197,72425],#[8099,26531,55296,73728,55296,36864,18432,0]],(-14),73728,2^60⟩),(⟨EasternCensus.owner81,false,#[#[57344,28672,0,(-16384),(-16384),0,28672,57344],#[(-57344),(-28672),0,16384,16384,0,(-28672),(-57344)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[184320,(-28672),(-57344),(-73728),(-73728),(-57344),(-28672),184320],#[0,28672,57344,73728,73728,57344,28672,45056]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[8192,0,(-30720),(-55296),(-55296),(-30720),0,188416],#[(-8192),0,30720,55296,55296,30720,0,(-8192)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-394482),(-402674),(-427250),(-457970),(-457970),(-433394),(-402674),(-394482)],#[394482,402674,433394,457970,457970,427250,402674,394482]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-568078),(-584462),(-582414),(-598798),(-587534),(-603918),(-601870),(-618254)],#[0,(-16384),(-14336),(-30720),(-19456),(-35840),(-33792),(-50176)]],(-14),(-618254),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-2048),14336,30720,92160,40960,57344,55296],#[(-24576),(-26624),(-10240),(-16384),0,16384,32768,30720]],(-14),30720,2^60⟩))
def bank7:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,894194,183296,538624,391912,598016,164864,3118080,155648,2227200,845825,894195,151552,894196,894194,1355592,931840,894194,894194,4887552,894194,894194,894232,1391431,151552,6974464,(-234738),894195,460800,356352,572416,6773760,32768,379904,443392,894195,32768,5152768,32768,894195,1448123,350208,32768,7275520,183296,1181697,443392,894195,32768,894195,521216,4963328,894194,454656,32768,8881152,32768,894194,1585805,894195],#[0,2861801,1947647,1552384,1552384,1947647,2898105,0,0,0,897024,602112,602112,897024,1552384,2855935,1947647,897024,360448,131072,131072,360448,897024,1953976,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1947647,897024,360448,131072,131072,360448,897024,0,0,1559551,897024,602112,602112,897024,1552384,2959545,0,2863103,1947647,1552384,1552384,1947647,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank10,bank11,bank12,bank13,bank14,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[],#[],#[],#[],#[],#[15],#[8,16],#[17],#[6,9,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,9,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518847,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924393086
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,0⟩,⟨1,1,12288⟩),(9,⟨1,1,186⟩,⟨1,1,186⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠15) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m203,m203,m203,m203,m203,m203,m203,m203,m203,m203,m203,m2,m203,m117,m203,m203,m203,m203,m203,m203,m203,m203,m203,m4,m203,m203,m203,m203,m203,m5,m203,m203,m203,m203,m203,m7,m203,m203,m203,m199,m203,m87,m203,m203,m203,m203,m203,m10,m203,m203,m203,m203,m203,m203,m203,m9,m203,m203,m203,m12,m203,m203,m203,m203]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[37497,27257,22528,20480,15751,9607,(-633),(-10873),(-15602),(-17650),(-22379),(-28523),(-30571),(-12921),0]) (.tiny #[0,(-6144),(-10873),(-17017),(-21746),(-26475),(-32619),(-37348),(-42077),(-46806),(-51535),(-57679),(-62408),(-67137),(-71866)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 186 #[0,(-651),(-1302),(-1953),(-2604),(-3255),(-3906)]) (.straight 1 186 #[0,(-651),(-1302),(-1953),(-2604),(-3255),(-3906)]) rfl rfl rfl EasternCensus.covers50,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 7168 #[0,14336,0,(-50176)]) (.tiny #[125170,110834,86258,71922,47346,22770,8434,(-16142),(-30478),(-55054),(-79630),(-93966),(-118542),(-132878),(-102158)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,682226,682226,682226]) (.straight 1 0 #[0,28672,0,398578]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137588+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart1123fe1b20
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2536a48a6e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,57,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner14,false,(Array.replicate 10 #[3262,2330,1398,466,(-466),(-1398),(-2330),(-3262)]),(-62),3728,2^60⟩,⟨EasternCensus.owner14,true,(Array.replicate 10 #[(-3262),(-2330),(-1398),(-466),466,1398,2330,3262]),(-82),5592,2^60⟩),(⟨EasternCensus.owner34,false,#[#[30885,16549,10405,8932,6884,4096,0,(-4096)],#[(-8780),(-10253),(-12301),(-18445),(-19185),(-23281),(-27377),4096],#[(-152),(-1625),(-3673),(-9817),(-15961),(-26201),(-40537),12004]],(-6),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[407314,399410,393266,385361,379217,368977,362833,407314],#[(-356689),(-362833),(-370738),(-376882),(-383026),(-390930),(-399410),(-407314)],#[44481,36577,30433,24289,16384,10240,0,(-6144)]],(-16),30720,2^60⟩)),((⟨EasternCensus.owner45,false,(Array.replicate 5 #[36925,26375,15825,5275,(-5275),(-15825),(-26375),(-36925)]),(-30),19921,2^60⟩,⟨EasternCensus.owner45,true,(Array.replicate 5 #[(-24003),(-17145),(-10287),(-3429),3429,10287,17145,24003]),(-40),14383,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-2590),(-1850),(-1110),(-370),370,1110,1850,2590]),(-35),(-1424),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-644),(-460),(-276),(-92),92,276,460,644]),(-49),2088,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[391706,392902,393627,392902,390727,390002,389277,388552],#[(-370463),(-374559),(-386847),(-387572),(-382196),(-385652),(-389748),(-388552)],#[5800,6996,2900,4096,8192,4096,0,(-12288)]],(-14),8954,2^60⟩,⟨EasternCensus.owner58,true,#[#[(-4096),0,30433,(-3498),(-2900),(-4096),0,(-4096)],#[7594,8192,6996,385579,8790,7594,8192,4096],#[(-6996),(-2900),(-4096),0,(-2900),(-6996),(-2900),(-6996)]],(-26),(-2900),2^60⟩),(⟨EasternCensus.owner66,false,#[#[55296,49152,30720,0,(-30720),(-49152),(-55296),(-61440)],#[116736,110592,229905,86016,324370,36864,6144,0]],(-12),61440,2^60⟩,⟨EasternCensus.owner66,true,#[#[(-36917),(-43061),(-49205),69368,(-53),6091,6144,0],#[(-1045692),(-1051836),(-1051783),(-1021063),(-854085),(-996487),(-1002631),(-1008775)]],(-14),(-1045692),2^60⟩)),((⟨EasternCensus.owner67,false,#[#[8192,0,(-8192),(-16384),(-16384),(-8192),0,8192],#[(-564706),(-556514),(-548322),(-540130),(-540130),(-548322),(-556514),(-564706)]],(-14),(-556514),2^60⟩,⟨EasternCensus.owner67,true,#[#[25296,17104,8192,0,720,8912,13008,25296],#[(-8192),0,4096,12288,82270,4816,(-3376),(-12288)]],(-14),13008,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-224213),(-199637),(-186530),(-161954),(-133407),(-124271),(-99695),(-86587)],#[(-124518),(-99942),(-86835),(-62259),(-37683),(-24576),0,13107],#[78395,102971,116079,140655,165231,178338,202914,216021]],(-28),(-1),2^60⟩,⟨EasternCensus.owner68,true,#[#[147456,139264,114688,106496,81920,57344,49152,24576],#[98304,90112,65536,57344,32768,8192,0,(-24576)],#[0,(-8192),(-32768),(-40960),(-3383),(-90112),(-98304),(-122880)]],(-14),122880,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-595446),(-595446),(-595446),(-595446),(-595446),(-595446),(-595446),(-595446)],#[659221,595446,595446,595446,595446,595446,595446,659221],#[2335,0,0,0,0,0,0,2335]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-384951),(-384951),(-384951),(-384951),(-384951),(-384951),(-384951),(-384951)],#[0,(-63775),(-63775),(-63775),(-63775),(-63775),(-63775),0],#[467446,444631,444631,465111,444631,444631,444631,467446]],(-21),1,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-12288),12288,24576,36864,36864,24576,0,(-36864)],#[(-12288),0,24576,159090,36864,24576,0,(-36864)]],(-7),26112,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-70065),(-33201),(-8625),48878,54837,12288,0,36864],#[(-901592),(-864728),(-827864),(-803288),(-791000),(-791000),(-803288),(-794664)]],(-21),(-789465),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[39199,0,0,12288,0,0,0,0],#[0,0,0,0,0,0,1761,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,1761,0,0,0,0,0,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-78940),(-45056),(-23367),0,0,(-10537),(-45056),(-147456)],#[(-72744),(-49377),(-18379),96738,95998,0,(-67531),(-84444)]],(-7),(-69672),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-70154),(-45578),(-44369),(-19793),3574,3574,(-21002),(-70154)],#[(-704770),(-681403),(-656827),(-655618),(-631042),(-623927),(-655618),(-704770)]],(-9),(-698124),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[324086,313846,336087,312915,313846,324086,313846,324086],#[0,10240,0,10240,11172,932,10240,0]],(-14),324086,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,4096,0,(-10240),(-11172),(-932),4096,0],#[4096,0,5028,15268,14336,4096,0,4096]],(-14),4096,2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,28672,0,8192,8192,0,28672,0],#[0,(-88351),(-65823),(-74015),(-74015),(-65823),(-88351),(-65823)]],(-14),(-65823),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),0,(-22528),(-14336),(-14336),(-22528),0,(-22528)],#[88351,0,22528,14336,14336,22528,0,88351]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[8912,(-11568),(-3376),(-23856),(-23856),(-3376),0,50932],#[(-11568),8912,12288,32768,32768,12288,20480,0]],(-14),8912,2^60⟩,⟨EasternCensus.owner77,true,#[#[516902,454877,458418,442114,442114,462594,465415,516902],#[(-268255),(-247775),(-244954),(-224474),(-224474),(-240779),(-237238),(-257718)]],(-14),217639,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-9807),14376,(-9807),(-9807),2481,(-9807),0],#[(-10739),(-932),(-13220),(-932),0,(-13220),(-932),(-10739)]],(-14),(-10739),2^60⟩,⟨EasternCensus.owner78,true,#[#[298053,308399,332582,288246,288246,300534,288246,298053],#[0,20777,(-2481),9807,9807,(-2481),(-10346),2048]],(-14),298053,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[85164,66732,48300,(-6996),46860,60158,73972,92404],#[(-18432),0,13814,62537,190167,62537,7241,(-11191)]],(-14),73972,2^60⟩,⟨EasternCensus.owner79,true,#[#[36864,18432,0,(-55296),(-11641),1017,11257,29689],#[(-216659),(-198227),(-187987),0,(-131673),(-150105),(-205401),(-223833)]],(-14),(-186970),2^60⟩),(⟨EasternCensus.owner80,false,#[#[(-692594),(-680306),(-643442),(-607860),(-595572),(-558708),(-546420),(-534132)],#[(-285181),(-272893),(-236029),(-223741),(-188158),(-151294),(-139006),0]],(-14),(-819313),2^60⟩,⟨EasternCensus.owner80,true,#[#[63911,73728,61440,24576,12288,0,12288,0],#[0,(-12288),0,(-12288),(-24576),(-36864),(-73728),(-63911)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[(-447990),(-433367),(-449751),(-478423),(-478423),(-449751),(-433367),(-222135)],#[404695,433367,449751,478423,478423,449751,433367,447990]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-14623),0,(-28672),(-45056),(-45056),(-28672),0,(-14623)],#[14623,0,28672,45056,45056,28672,0,14623]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[65249,55296,24576,0,0,30720,55296,241951],#[(-65249),(-55296),(-30720),0,0,(-24576),(-55296),(-65249)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-441846),(-451799),(-482519),(-507095),(-507095),(-482519),(-451799),(-441846)],#[441846,451799,482519,507095,507095,482519,451799,441846]],(-14),0,2^60⟩)))
def axisTuples5:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[0,(-16384),(-24213),27721,14627,(-50830),(-58659),(-63772)],#[55943,50830,43001,26617,0,16384,8555,(-7829)]],(-14),(-7829),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-3442),12942,29326,93964,48194,64578,72407],#[(-85705),(-77877),(-61493),(-59009),(-42625),(-26241),0,(-13299)]],(-14),(-13299),2^60⟩)
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],0,(-12)⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252652,155648,888023,183296,541461,392742,988583,164864,3118080,155648,2227200,839089,888022,(-824749),888027,178688,888033,888023,888023,131072,4887552,888026,888025,888027,888024,(-281814),6974464,(-228567),1362876,460800,888023,574177,6773760,32768,408576,443392,4849664,32768,5152768,32768,1001841,888027,255713,32768,7275520,183296,888026,888023,1014221,32768,888027,522977,888034,497377,888023,32768,8881152,32768,888023,888026,1448998],#[0,2863449,1945540,1550623,1550623,1946819,2890154,0,2864005,0,897024,602112,602112,897024,1554719,2896277,1940295,897024,360448,131072,131072,360448,897024,1990196,1550623,602112,131072,0,0,131072,602112,1550623,1550623,602112,131072,0,0,131072,602112,1550623,1941494,897024,360448,131072,131072,360448,897024,0,0,1560967,897024,602112,602112,897576,1554719,2868312,0,0,1939023,1550623,1550623,1940295,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank30,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1 axisTuples5.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,9,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551359,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091023848537470
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-932)⟩,⟨1,1,932⟩),(8,⟨1,1,(-10550)⟩,⟨1,1,6858⟩),(9,⟨1,1,740⟩,⟨1,1,184⟩)]
theorem extraOK:∀i s:Cell,(i=55 → s≠8) → chart.extra i s=true:=by
 have blocked55:∀s:Cell,s≠8 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h55
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m204,m204,m204,m204,m204,m204,m204,m204,m204,m204,m204,m2,m204,m117,m204,m204,m204,m204,m204,m204,m204,m204,m204,m4,m204,m204,m204,m204,m204,m5,m204,m204,m204,m204,m204,m7,m204,m204,m204,m46,m204,m87,m204,m204,m204,m204,m204,m10,m204,m204,m204,m204,m204,m204,m204,m205,m204,m204,m204,m12,m204,m204,m204,m204]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-932) #[0,3262,6524,9786,13048,16310,19572,22834,26096,29358,32620]) (.straight 1 932 #[0,(-3262),(-6524),(-9786),(-13048),(-16310),(-19572),(-22834),(-26096),(-29358),(-32620)]) rfl rfl rfl EasternCensus.covers14,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[22105,7769,1625,152,(-1896),(-8040),(-9513),(-12876),(-16972),(-18445),(-22541),(-23281),(-27377),(-31473),0]) (.tiny #[50625,42721,36576,28672,22528,12288,6144,(-1761),(-7905),(-14049),(-21953),(-30433),(-38337),(-44481),0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-10550) #[0,36925,73850,110775,147700,184625]) (.straight 1 6858 #[0,(-24003),(-48006),(-72009),(-96012),(-120015)]) rfl rfl rfl EasternCensus.covers45,
PrefixBooks.axes 9 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 740 #[0,(-2590),(-5180),(-7770),(-10360),(-12950),(-15540)]) (.straight 1 184 #[0,(-644),(-1288),(-1932),(-2576),(-3220),(-3864)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[21243,17147,4859,4134,5330,6054,1958,3154,2430,1705,979,254,(-471),(-1196),0]) (.tiny #[3498,4096,2900,4096,4694,3498,4096,0,4096,2900,598,1196,0,4096,0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[(-348731),(-324155),(-311048),(-286472),(-273365),(-248789),(-224213),(-211106),(-186530),(-173423),(-148847),(-124271),(-111164),(-86588),(-73480)]) (.tiny #[245760,237568,212992,204800,180224,155648,147456,122880,114688,90112,65536,57344,32768,24576,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-595446),0,0]) (.straight 1 0 #[0,(-384951),(-448726),(-4095)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.1 axisTuples5.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137590+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart2536a48a6e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart07104eb520
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[3654,2610,1566,522,(-522),(-1566),(-2610),(-3654)]),(-83),7820,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[3654,2610,1566,522,(-522),(-1566),(-2610),(-3654)]),(-93),2600,2^60⟩),(⟨EasternCensus.owner12,false,(Array.replicate 11 #[1792,1280,768,256,(-256),(-768),(-1280),(-1792)]),(-76),256,2^60⟩,⟨EasternCensus.owner12,true,(Array.replicate 11 #[(-2828),(-2020),(-1212),(-404),404,1212,2020,2828]),(-84),2828,2^60⟩)),((⟨EasternCensus.owner23,false,(Array.replicate 10 #[8218,5870,3522,1174,(-1174),(-3522),(-5870),(-8218)]),(-70),0,2^60⟩,⟨EasternCensus.owner23,true,(Array.replicate 10 #[7308,5220,3132,1044,(-1044),(-3132),(-5220),(-7308)]),(-70),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[7449,5401,3353,1305,0,2107,(-2019),(-1989)],#[613230,613259,609134,611240,609936,607888,605840,605869],#[0,(-2048),(-4096),(-6144),169942,(-14336),(-24576),(-38912)]],(-6),614535,2^60⟩,⟨EasternCensus.owner34,true,#[#[58651,51200,45056,53623,52552,14336,0,51345],#[44315,36864,23835,17691,10240,0,(-14336),(-28672)],#[58651,52507,46363,156063,145905,14336,0,(-6144)]],(-16),77083,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner43,false,(Array.replicate 6 #[7308,5220,3132,1044,(-1044),(-3132),(-5220),(-7308)]),(-44),(-2088),2^60⟩,⟨EasternCensus.owner43,true,(Array.replicate 6 #[10227,7305,4383,1461,(-1461),(-4383),(-7305),(-10227)]),(-42),0,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-3654),(-2610),(-1566),(-522),522,1566,2610,3654]),(-35),(-2640),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-3654),(-2610),(-1566),(-522),522,1566,2610,3654]),(-49),4668,2^60⟩)),((⟨EasternCensus.owner57,false,(Array.replicate 4 #[4536,3240,1944,648,(-648),(-1944),(-3240),(-4536)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[98,70,42,14,(-14),(-42),(-70),(-98)]),(-28),0,2^60⟩),(⟨EasternCensus.owner66,false,#[#[36864,18432,24576,18432,0,6144,0,(-14570)],#[51434,36864,43008,264007,18432,24576,18432,0]],(-12),43008,2^60⟩,⟨EasternCensus.owner66,true,#[#[473607,467463,461319,492039,510471,528903,535047,528903],#[(-168723),(-174867),(-156435),(-125715),132731,(-101139),(-107283),(-113427)]],(-14),360180,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[16196,8004,8192,0,3986,19141,27333,23195],#[(-19209),(-23346),(-8192),0,60394,(-4206),4166,(-12209)]],(-14),3986,2^60⟩,⟨EasternCensus.owner67,true,#[#[8192,0,7569,(-623),394,8586,11410,19602],#[(-8192),0,2825,11017,12033,3841,11410,3218]],(-14),11410,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-163634),(-140077),(-126645),(-108327),(-89656),(-76577),(-57906),(-44828)],#[(-69093),(-50421),(-36989),(-18672),0,13078,36636,44828],#[441991,460662,473740,553098,510730,524161,547719,555911]],(-28),437104,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-684552),(-692744),(-712731),(-713717),(-733704),(-741896),(-761883),(-669252)],#[684552,676360,656373,648181,635400,615413,607221,587234],#[97318,89126,69139,60947,52755,28179,19987,0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[3304008,3304008,3304008,3304008,3304008,3304008,3304008,3304008],#[1592602,1592602,1592602,1592602,1592602,1592602,1592602,1644017],#[9438,0,0,0,0,0,0,0]],(-21),4900706,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-1510702),(-1510702),(-1510702),(-1510702),(-1510702),(-1510702),(-1510702),(-1510702)],#[66808,0,0,0,0,0,0,52197],#[1528279,1506606,1506606,1506606,1520191,1506606,1506606,1520974]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[24576,49152,61440,105091,73728,61440,36864,0],#[(-12288),0,24576,36864,36864,24576,0,(-36864)]],(-7),62976,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-61440),(-24576),0,60178,65514,0,(-24576),12288],#[(-36864),0,36864,61440,73728,73728,61440,36864]],(-21),50688,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[175,(-1912),(-1912),(-3999),(-4608),(-5217),(-5826),(-7130)],#[36512,5218,3131,10810,1913,609,0,(-609)],#[2595,0,(-609),(-1218),(-2522),(-3131),(-3740),(-5827)]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1536203),(-1537247),(-1537247),(-1539334),(-1540378),(-1540378),(-1536735),(-1543509)],#[1543509,1541857,1540378,1540378,1547448,1537247,1537247,1536203],#[(-2180),0,(-3833),(-4877),(-6964),(-6964),(-7051),(-9486)]],(-21),(-2356),2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-49152),0,49152,111354,98304,98304,81920,49152],#[(-48415),0,32768,49152,220470,32768,0,49152]],(-21),100352,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-54220),(-32768),0,65068,16384,0,0,(-8529)],#[(-49152),0,32768,199718,200816,40623,40623,24239]],(-21),42671,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-34994),(-7588),16988,37911,36607,12031,0,(-110849)],#[(-47025),(-27406),0,24576,24576,0,(-11634),(-62752)]],(-7),(-7346),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-72950),(-72950),(-48374),(-23798),0,(-6528),(-31104),(-80256)],#[334070,351341,375917,506699,400493,400493,375917,330870]],(-9),330614,2^60⟩),(⟨EasternCensus.owner75,false,#[#[25184,19372,30954,2348,0,10240,0,9457],#[0,9457,(-783),9457,7109,(-3131),(-9915),(-12792)]],(-14),9457,2^60⟩,⟨EasternCensus.owner75,true,#[#[1377810,1376570,1366330,1356090,1352959,1363199,1352959,1363199],#[(-10240),0,(-10240),0,(-3131),(-13371),(-23611),(-24851)]],(-14),1352959,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[14336,43008,14336,8192,8192,14336,36864,59392],#[(-59392),(-36864),0,(-8192),(-8192),0,(-36864),39126]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[14336,43008,14336,8192,8192,14336,43008,14336],#[54520,(-36864),0,(-8192),(-8192),0,(-36864),39909]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[1526468,1505988,1516317,1522050,1522050,1523361,1515113,1535593],#[0,20480,12231,13543,44873,19276,29605,9125]],(-14),1535592,2^60⟩,⟨EasternCensus.owner77,true,#[#[20480,0,10597,16330,(-4150),16330,8349,28829],#[0,33963,12500,32980,12500,18232,28829,8349]],(-14),28829,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-15223),(-12596),(-24884),(-27232),(-14944),(-27232),(-15727)],#[(-11505),0,(-12288),0,212,(-14636),(-12009),(-24297)]],(-14),(-27232),2^60⟩,⟨EasternCensus.owner78,true,#[#[14611,5997,3131,(-9157),(-12288),0,(-12288),0],#[939828,952116,939828,956190,948985,936697,933831,925216]],(-14),939827,2^60⟩),(⟨EasternCensus.owner79,false,#[#[1115988,1134420,1135147,1116715,1098283,1125869,1144301,1162733],#[(-28312),(-9880),17705,196139,17705,(-727),0,18432]],(-14),1134420,2^60⟩,⟨EasternCensus.owner79,true,#[#[22676,4244,(-14188),(-69484),(-73728),(-18432),0,18432],#[(-14188),4244,59540,77972,73728,55296,0,(-18432)]],(-14),4244,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner80,false,#[#[(-47906),(-47202),(-59490),(-61440),(-49152),(-12288),0,12288],#[(-73728),(-61440),(-24576),(-12288),0,(-1950),(-14238),(-13534)]],(-14),(-61440),2^60⟩,⟨EasternCensus.owner80,true,#[#[12288,0,(-12288),(-24576),(-36864),(-59662),(-47374),(-59662)],#[59662,47374,59662,47374,24576,12288,0,(-12288)]],(-14),0,2^60⟩),(⟨EasternCensus.owner81,false,#[#[0,2262,(-26410),(-42794),(-43306),(-26410),2262,(-16744)],#[16744,(-2262),26410,43306,42794,26410,(-2262),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-3045),0,(-28672),(-45056),(-45056),(-12288),512,(-17656)],#[17656,(-512),28672,45056,45056,28672,0,3045]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[215614,24576,(-6144),(-30720),(-30720),0,24576,30146],#[(-30146),(-24576),0,30720,30720,6144,(-24576),(-46890)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-1460479),(-1482010),(-1512730),(-1537306),(-1537306),(-1506586),(-1482010),(-1306933)],#[1475090,1482010,1506586,1537306,1537306,1512730,1482010,1460479]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[49152,32768,16384,0,42266,(-26969),(-43353),(-59737)],#[49152,32768,16384,0,42619,(-26969),(-43353),(-59737)]],(-14),(-10585),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-108919),(-92535),(-76151),(-2083),(-49152),(-32768),(-16384),0],#[(-32768),(-16384),0,74068,81244,43383,59767,76151]],(-14),(-32768),2^60⟩)))
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,142376,251620,160215,530527,183296,501037,391168,607090,164864,3118080,155648,2227200,852695,150947,1948954,1948962,(-1357950),1426139,921933,1948953,167936,4887552,1948956,584122,1948958,1948957,153814,6974464,(-1289498),1948957,459757,1948954,577276,6773760,32768,1948955,442349,1964547,32768,5152768,32768,980696,1434493,284672,32768,7275520,183296,1167362,1948955,1948955,32768,1948959,526076,1948958,492772,452394,32768,8881152,32768,1948954,1948956,1948957],#[0,2878968,1949548,1557122,1555006,1948841,2888608,0,2866380,0,902243,602112,602112,899111,1548178,2863181,1946125,903435,362535,131072,131072,360448,897024,1942092,1556006,602112,131072,0,0,131072,602624,1541394,1553658,602112,131072,0,0,131072,602112,1539046,1942241,899111,360448,131072,131072,360448,897024,0,0,1554788,897024,602112,602112,897024,1550543,2878952,0,2869532,1936381,1541394,1538263,1932465,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank7,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5,10],#[],#[],#[],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,26],#[],#[3,6,9,18,27],#[5],#[4,8,14,28],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302628885633662975,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551359,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924393342
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,(-1044)⟩,⟨1,1,(-1044)⟩),(4,⟨1,1,(-512)⟩,⟨1,1,808⟩),(5,⟨1,1,(-2348)⟩,⟨1,1,(-2088)⟩),(8,⟨1,1,(-2088)⟩,⟨1,1,(-2922)⟩),(9,⟨1,1,1044⟩,⟨1,1,1044⟩),(10,⟨1,1,(-1296)⟩,⟨1,1,(-28)⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠15 ∧ s≠57) → (i=55 → s≠8) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠15 ∧ s≠57 → chart.extra 39 s=true:=by decide +kernel
 have blocked55:∀s:Cell,s≠8 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39 h55
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39 eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m206,m206,m206,m206,m206,m206,m206,m206,m206,m206,m206,m2,m206,m117,m206,m206,m206,m206,m206,m206,m206,m206,m206,m4,m206,m206,m206,m206,m206,m5,m206,m206,m206,m206,m206,m7,m206,m206,m206,m207,m206,m87,m206,m206,m206,m206,m206,m10,m206,m206,m206,m206,m206,m206,m206,m203,m206,m206,m206,m12,m206,m206,m206,m206]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1044) #[0,3654,7308,10962,14616,18270,21924,25578,29232,32886,36540,40194,43848,47502,51156]) (.straight 1 (-1044) #[0,3654,7308,10962,14616,18270,21924,25578,29232,32886,36540,40194,43848,47502,51156]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-512) #[0,1792,3584,5376,7168,8960,10752,12544,14336,16128,17920,19712]) (.straight 1 808 #[0,(-2828),(-5656),(-8484),(-11312),(-14140),(-16968),(-19796),(-22624),(-25452),(-28280),(-31108)]) rfl rfl rfl EasternCensus.covers12,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-2348) #[0,8218,16436,24654,32872,41090,49308,57526,65744,73962,82180]) (.straight 1 (-2088) #[0,7308,14616,21924,29232,36540,43848,51156,58464,65772,73080]) rfl rfl rfl EasternCensus.covers23,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[620679,618631,616583,614535,612487,610439,609134,611240,607115,607145,605840,605869,603821,603850,603880]) (.tiny #[102966,95515,82486,75035,68891,58651,44315,29979,22528,16384,10240,0,(-14336),(-28672),22673]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 (-2088) #[0,7308,14616,21924,29232,36540,43848]) (.straight 1 (-2922) #[0,10227,20454,30681,40908,51135,61362]) rfl rfl rfl EasternCensus.covers43,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 1044 #[0,(-3654),(-7308),(-10962),(-14616),(-18270),(-21924)]) (.straight 1 1044 #[0,(-3654),(-7308),(-10962),(-14616),(-18270),(-21924)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 (-1296) #[0,4536,9072,13608,18144]) (.straight 1 (-28) #[0,98,196,294,392]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers66,
PrefixBooks.axes 15 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[(-232727),(-214055),(-200623),(-182306),(-163634),(-150556),(-126999),(-118806),(-95249),(-81817),(-63500),(-44828),(-31750),(-13078),0]) (.tiny #[0,(-8192),(-28179),(-36371),(-56358),(-69139),(-77331),(-97318),(-105510),(-125497),(-126483),(-146470),(-154662),(-174649),(-82018)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,3304008,4896610,4896610]) (.straight 1 0 #[0,(-1510702),(-1510702),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[36687,5393,3306,1219,1219,(-868),(-1477),(-2086),(-3390),(-3999),(-4608),(-5217),(-6521),(-7130),(-7739)]) (.tiny #[7306,5654,4175,3131,2523,1044,0,0,(-2087),(-3131),(-3131),(-4175),(-6262),(-6262),(-7306)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart07104eb520
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart27035a3796
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner12,false,(Array.replicate 11 #[4711,3365,2019,673,(-673),(-2019),(-3365),(-4711)]),(-76),673,2^60⟩,⟨EasternCensus.owner12,true,(Array.replicate 11 #[(-4711),(-3365),(-2019),(-673),673,2019,3365,4711]),(-84),4711,2^60⟩),(⟨EasternCensus.owner34,false,#[#[14336,10240,6144,4096,0,(-4096),10240,(-12288)],#[2048,0,(-4096),(-8192),(-12288),(-16384),(-18432),6144],#[30720,26624,24576,22528,16384,10240,0,13067]],(-6),34816,2^60⟩,⟨EasternCensus.owner34,true,#[#[10240,4096,0,(-4096),0,0,(-8192),(-12288)],#[45056,41894,34816,28672,18432,4096,0,(-4096)],#[(-129052),(-133148),(-131100),0,18432,(-149532),(-163868),(-178204)]],(-16),(-131100),2^60⟩)),((⟨EasternCensus.owner43,false,(Array.replicate 6 #[(-5152),(-3680),(-2208),(-736),736,2208,3680,5152]),(-44),1472,2^60⟩,⟨EasternCensus.owner43,true,(Array.replicate 6 #[4116,2940,1764,588,(-588),(-1764),(-2940),(-4116)]),(-42),0,2^60⟩),(⟨EasternCensus.owner64,false,#[#[42365,36864,18432,0,(-16916),18432,(-39410),(-73085)],#[23933,7016,0,(-18432),54671,(-67584),(-86016),(-91517)],#[60797,43008,36864,235920,0,(-30720),(-49152),(-56168)]],(-14),(-643),2^60⟩,⟨EasternCensus.owner64,true,#[#[36864,79872,30720,109949,109949,6144,0,36864],#[36864,36864,30720,30720,18432,0,0,(-6144)],#[0,0,6144,0,(-12288),(-18432),(-36864),(-43008)]],(-16),30720,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[0,(-10249),(-12307),(-20499),(-20499),(-12307),(-8192),0],#[(-2057),7557,10249,18441,90131,10249,8192,0]],(-14),(-2058),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-2057),(-10249),(-14364),(-20499),(-20499),(-10327),(-10249),0],#[(-8192),0,2057,81939,81939,4115,0,(-8192)]],(-14),(-10250),2^60⟩),(⟨EasternCensus.owner68,false,#[#[150917,168564,180676,237499,237372,231091,248738,260851],#[(-370784),(-353137),(-341025),(-320369),(-277366),(-290610),(-272963),(-260851)],#[0,17647,29759,47406,157310,80174,97821,109933]],(-28),(-3921),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-68895),(-77087),(-99247),(-107439),(-93432),(-137790),(-145982),(-168142)],#[68895,60703,38544,30352,22160,0,(-8192),(-30352)],#[44319,36127,13968,63594,0,(-24576),(-32768),(-54928)]],(-14),(-54928),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[55296,55296,55296,55296,55296,55296,55296,55296],#[0,(-55296),(-55296),(-49152),(-49152),(-55296),(-55296),(-55296)],#[20480,0,0,0,0,0,0,20480]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4096),8192,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[55296,0,0,6144,6144,0,0,0],#[20480,0,0,0,0,0,0,20480]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-92504),(-19067),(-40670),(-28382),(-28382),(-40670),0,(-102110)],#[(-27258),0,24576,216182,36864,24576,0,(-36864)]],(-7),(-54104),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-61721),(-24857),(-281),59755,69995,24576,12288,0],#[(-49152),(-12288),12288,24576,24576,12288,0,12569]],(-21),26112,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-668684),(-668684),(-668684),(-668684),(-668684),(-668684),(-668684),(-668684)],#[687116,668684,668684,687116,687116,668684,668684,668684],#[0,0,0,0,0,0,2057,0]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,18432,18432,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-98304),(-49152),(-16384),0,45555,39909,(-9243),(-42011)],#[0,49152,81920,303504,303504,81920,49152,56293]],(-21),58341,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-152264),(-103112),(-70344),0,(-53960),(-70344),(-80476),(-96860)],#[(-49152),0,32768,253632,253463,32768,22636,6252]],(-21),(-45660),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[0,43652,68228,92804,92804,68228,19076,0],#[0,24576,68228,92804,168589,68228,19076,(-4077)]],(-7),95876,2^60⟩,⟨EasternCensus.owner74,true,#[#[0,(-23153),25999,92804,92804,73728,49152,0],#[(-168589),(-145436),(-96284),(-71708),0,(-94861),(-119437),(-168589)]],(-9),(-91789),2^60⟩),(⟨EasternCensus.owner75,false,#[#[3598,(-10240),0,(-10240),(-10113),127,(-6642),3598],#[(-13838),(-3598),(-10367),(-127),1346,(-10240),0,(-10240)]],(-14),(-10240),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,127,25201,(-13711),(-13711),25201,(-8854),127],#[(-3598),5383,0,10240,10240,0,(-3598),(-3471)]],(-14),(-3471),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[1241100,1269772,1241100,1243148,1243148,1241100,1263628,1241100],#[57344,(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),1241100,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-305152),(-276480),(-305152),(-303104),(-303104),(-305152),(-276480),0],#[835596,755724,778252,776204,776204,778252,755724,835596]],(-14),473100,2^60⟩),(⟨EasternCensus.owner77,false,#[#[0,(-20480),(-40960),(-32768),(-61440),(-40960),(-20480),0],#[(-22537),(-2057),18423,38903,44902,18423,0,(-22537)]],(-14),(-22537),2^60⟩,⟨EasternCensus.owner77,true,#[#[20480,(-12569),(-20480),(-12288),(-12288),(-20480),0,20480],#[(-94196),(-73716),(-53236),(-14315),(-14315),(-53236),(-34795),(-81627)]],(-14),(-73716),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-1463),36864,(-1463),2057,36864,2057,0],#[0,(-2057),(-14345),(-9),1463,(-10825),1463,0]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[473090,475148,509954,475148,475148,509954,475148,473217],#[1930,0,(-12288),3394,0,(-12288),0,2057]],(-14),475147,2^60⟩),(⟨EasternCensus.owner79,false,#[#[0,(-18432),(-36864),(-21531),(-21404),(-2972),8827,27259],#[(-672122),(-653690),(-641891),(-623459),(-437870),(-607999),(-626431),(-644863)]],(-14),(-644863),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-8328),(-26760),(-45192),(-83597),(-102029),(-46733),(-28301),0],#[(-73728),(-55296),0,18432,0,(-18432),(-56836),(-75268)]],(-14),(-83597),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner80,false,#[#[(-10772),0,2091,(-10197),51243,88107,100395,112683],#[(-110592),(-98304),49669,0,235793,0,2091,12864]],(-14),2091,2^60⟩,⟨EasternCensus.owner80,true,#[#[(-455848),(-466106),(-459124),(-446836),(-459124),(-422260),(-409972),(-422260)],#[(-43846),(-56134),(-19270),234362,(-19270),(-6982),0,(-10258)]],(-14),(-466106),2^60⟩),(⟨EasternCensus.owner81,false,#[#[0,6144,(-22528),(-45056),(-45056),(-22528),6144,208896],#[0,(-6144),22528,45056,45056,22528,(-6144),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-6144),0,(-28672),(-51200),(-51200),(-22528),0,(-6144)],#[(-45056),(-51200),(-28672),0,0,(-22528),(-51200),(-45056)]],(-14),(-51200),2^60⟩)),((⟨EasternCensus.owner82,false,#[#[49152,30720,0,(-30720),(-30720),0,30720,49152],#[(-49152),(-30720),0,30720,30720,0,(-30720),(-49152)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[18432,0,(-30720),(-61440),(-61440),(-30720),0,18432],#[(-18432),0,30720,61440,61440,30720,0,(-18432)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[99948,83564,67180,108539,65536,16384,0,(-16384)],#[(-262644),(-279028),(-295412),(-251044),(-360948),(-346208),(-362592),(-378976)]],(-14),(-279028),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-107609),(-91225),(-74841),(-65536),(-49152),(-32768),(-16384),0],#[(-91225),(-74841),(-58457),(-42073),21352,(-16384),0,16384]],(-14),(-91225),2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253894,155648,494592,183296,506388,397312,608256,164864,3118080,155648,721921,818160,1083402,206848,1246228,(-489996),1277664,1059460,572544,1083404,4887552,391168,1083404,791527,1083408,151552,6974464,192512,1083408,466944,307200,582656,6773760,32768,1083404,449536,2044945,32768,5152768,32768,994043,1458201,1083404,32768,7275520,183296,1083406,449536,1025288,32768,1083406,531456,2002875,505856,403456,32768,8881152,32768,466944,1504258,1083408],#[0,2858978,1934716,1542144,1542144,1938754,2884977,0,2860401,1542144,890880,602112,602112,890880,1542144,2860403,1929205,890880,360448,131072,131072,360448,890880,1941774,1542144,602112,131072,0,0,131072,602112,1542144,1542144,602112,131072,0,0,131072,602112,1542270,1929205,890880,360448,131072,131072,360448,890880,0,0,1545741,890880,602112,602112,890880,1544201,2861036,0,2861031,1929205,1542144,1542144,1933241,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[25],#[17],#[4,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551079,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924393854
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1346)⟩,⟨1,1,1346⟩),(8,⟨1,1,1472⟩,⟨1,1,(-1176)⟩)]
theorem extraOK:∀i s:Cell,(i=13 → s≠3 ∧ s≠4 ∧ s≠9) → chart.extra i s=true:=by
 have blocked13:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠9 → chart.extra 13 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠13 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h13
 by_cases eq13:i=13
 · subst i; exact blocked13 s (h13 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq13) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m208,m208,m208,m208,m208,m208,m208,m208,m208,m208,m208,m2,m208,m209,m208,m208,m208,m208,m208,m208,m208,m208,m208,m4,m208,m208,m208,m208,m208,m5,m208,m208,m208,m208,m208,m7,m208,m208,m208,m208,m208,m87,m208,m208,m208,m208,m208,m10,m208,m208,m208,m208,m208,m208,m208,m208,m208,m208,m208,m12,m208,m208,m208,m208]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1346) #[0,4711,9422,14133,18844,23555,28266,32977,37688,42399,47110,51821]) (.straight 1 1346 #[0,(-4711),(-9422),(-14133),(-18844),(-23555),(-28266),(-32977),(-37688),(-42399),(-47110),(-51821)]) rfl rfl rfl EasternCensus.covers12,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[16384,12288,8192,6144,2048,(-2048),(-6144),(-10240),(-12288),(-16384),(-20480),(-24576),(-28672),(-30720),(-6144)]) (.tiny #[55296,49152,45056,38912,28672,14336,8192,4096,0,(-4096),(-8192),(-4096),(-8192),(-12288),(-16384)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1472 #[0,(-5152),(-10304),(-15456),(-20608),(-25760),(-30912)]) (.straight 1 (-1176) #[0,4116,8232,12348,16464,20580,24696]) rfl rfl rfl EasternCensus.covers43,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[66298,49381,42365,23933,7016,(-25219),(-43651),(-49152),(-67584),(-86016),(-102932),(-108433),(-140669),(-159101),(-164602)]) (.tiny #[73728,73728,67584,67584,55296,36864,36864,30720,30720,24576,6144,0,0,(-6144),30720]) rfl rfl rfl EasternCensus.covers64,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-219867),(-202220),(-190108),(-172461),(-160349),(-139693),(-122046),(-109934),(-92287),(-80175),(-59519),(-41872),(-29760),(-12113),0]) (.tiny #[0,(-8192),(-30352),(-38544),(-60703),(-68895),(-77087),(-99247),(-107439),(-129599),(-137791),(-145982),(-168142),(-176334),(-198494)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,55296,0,0]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-668684),0,0]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
PrefixBooks.axes 28 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers80,
PrefixBooks.axes 29 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart27035a3796
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd5affaac4
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartdd5affaac4.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137611+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartdd5affaac4
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd5affaac4
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=3) (h40:q 39=15) (h56:q 55=8) : original q≤550444:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137611 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartdd5affaac4
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4233605af8
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137610+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart4233605af8.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137610+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4233605af8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4233605af8
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=3) (h40:q 39=15) (omit56:q 55≠8) : original q≤550440:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137610 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart4233605af8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf96addfb4e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartf96addfb4e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartf96addfb4e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf96addfb4e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=3) (omit40:q 39≠15) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartf96addfb4e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbcc4b70542
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137599+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartbcc4b70542.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137599+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartbcc4b70542
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbcc4b70542
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=4) : original q≤550396:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137599 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartbcc4b70542
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartc4ddcc2c2c.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h45:q 44=40) (h35:q 34=14) (omit20:q 19≠58) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartc4ddcc2c2c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart835790be6c
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart835790be6c.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137611+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart835790be6c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart835790be6c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h45:q 44=40) (h35:q 34=3) (omit20:q 19≠58) : original q≤550444:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137611 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart835790be6c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8c781ba77f
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart8c781ba77f.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart8c781ba77f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8c781ba77f
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h45:q 44=40) (h35:q 34=4) (omit20:q 19≠58) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart8c781ba77f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte6555dbc8f
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharte6555dbc8f.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharte6555dbc8f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte6555dbc8f
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h45:q 44=40) (omit20:q 19≠58) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠14) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharte6555dbc8f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart74c0da4992
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart74c0da4992.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart74c0da4992
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart74c0da4992
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=55) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart74c0da4992
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8462ca55c1
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart8462ca55c1.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart8462ca55c1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8462ca55c1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (omit56:q 55≠8 ∧ q 55≠55) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart8462ca55c1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1123fe1b20
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137588+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart1123fe1b20.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137588+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart1123fe1b20
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1123fe1b20
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h56:q 55=8) (omit40:q 39≠15) : original q≤550352:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137588 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart1123fe1b20
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2536a48a6e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137590+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart2536a48a6e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137590+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart2536a48a6e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2536a48a6e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=57) (omit56:q 55≠8) : original q≤550360:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137590 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart2536a48a6e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart07104eb520
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart07104eb520.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart07104eb520
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart07104eb520
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (omit40:q 39≠15 ∧ q 39≠57) (omit56:q 55≠8) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart07104eb520
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart27035a3796
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart27035a3796.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart27035a3796
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart27035a3796
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (omit14:q 13≠3 ∧ q 13≠4 ∧ q 13≠9) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit14)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart27035a3796
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch0aa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=3) (p40:q 39=15) (p56:q 55=8):original q≤550468:=by
 exact le_trans (ActualChartdd5affaac4.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0ab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=3) (p40:q 39=15) (o56:q 55≠8):original q≤550468:=by
 exact le_trans (ActualChart4233605af8.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0a(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=3) (p40:q 39=15):original q≤550468:=by
 by_cases e:q 55=8
 · exact pricedBranch0aa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch0ab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
private theorem pricedBranch0b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=3) (o40:q 39≠15):original q≤550468:=by
 exact le_trans (ActualChartf96addfb4e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)) (by decide)
private theorem pricedBranch0(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=3):original q≤550468:=by
 by_cases e:q 39=15
 · exact pricedBranch0a q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch0b q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
private theorem pricedBranch1(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=4):original q≤550468:=by
 exact le_trans (ActualChartbcc4b70542.actual q p60 p30 p48 p36 p24 p12 p42 (by omega)) (by decide)
private theorem pricedBranch2aabaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (p35:q 34=14) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChartc4ddcc2c2c.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aababa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (p35:q 34=3) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChart835790be6c.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aababba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (p35:q 34=4) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChart8c781ba77f.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aababbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (o20:q 19≠58) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠14):original q≤550468:=by
 exact le_trans (ActualCharte6555dbc8f.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aababb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (o20:q 19≠58) (o35:q 34≠3 ∧ q 34≠14):original q≤550468:=by
 by_cases e:q 34=4
 · exact pricedBranch2aababba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aababbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (o20:q 19≠58) (o35:q 34≠14):original q≤550468:=by
 by_cases e:q 34=3
 · exact pricedBranch2aababa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aababb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p45:q 44=40) (o20:q 19≠58):original q≤550468:=by
 by_cases e:q 34=14
 · exact pricedBranch2aabaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=55):original q≤550468:=by
 exact le_trans (ActualChart74c0da4992.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2abb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (o56:q 55≠8 ∧ q 55≠55):original q≤550468:=by
 exact le_trans (ActualChart8462ca55c1.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2ab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (o56:q 55≠8):original q≤550468:=by
 by_cases e:q 55=55
 · exact pricedBranch2aba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch2abb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind)
private theorem pricedBranch2ba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p56:q 55=8) (o40:q 39≠15):original q≤550468:=by
 exact le_trans (ActualChart1123fe1b20.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2bba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=57) (o56:q 55≠8):original q≤550468:=by
 exact le_trans (ActualChart2536a48a6e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2bbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (o40:q 39≠15 ∧ q 39≠57) (o56:q 55≠8):original q≤550468:=by
 exact le_trans (ActualChart07104eb520.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind) (by omega)) (by decide)
private theorem pricedBranch2bb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (o40:q 39≠15) (o56:q 55≠8):original q≤550468:=by
 by_cases e:q 39=57
 · exact pricedBranch2bba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch2bbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind) (by omega)
private theorem pricedBranch2b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (o40:q 39≠15):original q≤550468:=by
 by_cases e:q 55=8
 · exact pricedBranch2ba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch2bb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
private theorem pricedBranchother(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (o14:q 13≠3 ∧ q 13≠4 ∧ q 13≠9):original q≤550468:=by
 exact le_trans (ActualChart27035a3796.actual q p60 p30 p48 p36 p24 p12 p42 (by grind)) (by decide)
theorem physicalConfinementInTheOriginalPrintedFortyTwoAtSixtyTwoRoom(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62)(high:550468<original q):q 13 = 9 ∧ q 39 = 15 ∧ q 55 = 8 ∧ (q 19 = 58 ∨ q 44 ≠ 40):=by
 have forbid : original q ≤ 550468 → False := not_le_of_gt high
 have a : q 13=9 := by
  by_contra h
  by_cases x : q 13=3
  · exact forbid (pricedBranch0 q p60 p30 p48 p36 p24 p12 p42 x)
  by_cases y : q 13=4
  · exact forbid (pricedBranch1 q p60 p30 p48 p36 p24 p12 p42 y)
  exact forbid (pricedBranchother q p60 p30 p48 p36 p24 p12 p42 ⟨x,y,h⟩)
 have b : q 39=15 := by
  by_contra h
  exact forbid (pricedBranch2b q p60 p30 p48 p36 p24 p12 p42 a h)
 have c : q 55=8 := by
  by_contra h
  exact forbid (pricedBranch2ab q p60 p30 p48 p36 p24 p12 p42 a b h)
 refine ⟨a,b,c,?_⟩
 by_cases y : q 19=58
 · exact Or.inl y
 refine Or.inr (fun z => ?_)
 exact forbid (pricedBranch2aaba q p60 p30 p48 p36 p24 p12 p42 a b c z y)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.physicalConfinementInTheOriginalPrintedFortyTwoAtSixtyTwoRoom
