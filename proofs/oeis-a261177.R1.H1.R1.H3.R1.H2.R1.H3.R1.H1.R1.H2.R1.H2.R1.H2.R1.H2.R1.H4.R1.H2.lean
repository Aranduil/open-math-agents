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
namespace OriginalBoard8.Tariffs.ActualChart073451e930
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,13,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-11172),(-7980),(-4788),(-1596),1596,4788,7980,11172]),(-66),14816,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1008),(-720),(-432),(-144),144,432,720,1008]),(-48),(-144),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[6144,0,(-4719),(-10863),(-17007),(-23151),(-29295),9942],#[(-99802),(-105946),(-112090),(-92331),(-122954),(-129098),(-135242),(-141386)],#[39535,34816,28672,140592,20480,10240,0,(-14336)]],(-6),(-75227),2^60⟩,⟨EasternCensus.owner34,true,#[#[43008,32768,26624,16384,17105,0,(-14336),(-28672)],#[100352,94208,83968,77824,67584,57344,43008,28672],#[61562,6144,0,(-6144),(-16384),(-30720),(-49152),(-32449)]],(-16),69632,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-13811),(-9865),(-5919),(-1973),1973,5919,9865,13811]),(-39),7455,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-30646),(-21890),(-13134),(-4378),4378,13134,21890,30646]),(-40),47876,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-15757),(-11255),(-6753),(-2251),2251,6753,11255,15757]),(-28),(-406),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-39508),(-28220),(-16932),(-5644),5644,16932,28220,39508]),(-33),(-15396),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[5796,4140,2484,828,(-828),(-2484),(-4140),(-5796)]),(-39),(-2604),2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4096),0,4096,7168,11264,7168,1780,(-2316)],#[9484,5388,0,7834,7168,11264,15360,11264]],(-12),11264,2^60⟩,⟨EasternCensus.owner61,true,#[#[606947,608811,612907,617003,617724,656743,617724,606604],#[1511,5607,6328,10424,14520,16384,12288,0]],(-10),623331,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1008),(-720),(-432),(-144),144,432,720,1008]),(-35),2416,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1008),(-720),(-432),(-144),144,432,720,1008]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[390699,382507,378028,369836,375294,383486,375294,392717],#[(-5458),103472,(-5458),2734,8192,0,(-4479),(-12671)]],(-14),378028,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-32768),(-8192),0,(-8192),(-7710),9817,5344,13536],#[(-13054),(-4862),0,65176,8674,482,25058,56349]],(-14),482,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[221910,284850,211723,274664,189526,197718,219999,228191],#[(-327802),(-264862),(-297329),(-275048),(-266856),(-258664),(-236383),(-228191)],#[(-22281),0,8192,30473,38665,46857,69138,77330]],(-28),(-22281),2^60⟩,⟨EasternCensus.owner68,true,#[#[112140,90623,82431,60915,52723,31207,23015,8192],#[89125,80933,59417,51225,29708,21516,0,(-8192)],#[(-175849),(-184041),(-205557),(-213749),(-235266),(-243458),(-264974),(-273166)]],(-14),(-85226),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-877733),(-877733),(-877445),(-876580),(-876580),(-876580),(-876292),(-876003)],#[871331,871331,871907,872196,872484,872484,872772,873349],#[11440,0,577,865,6611,1153,1442,15476]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[4633,4633,4633,4633,4633,4633,4633,4633],#[(-4633),(-4633),(-4633),(-3191),0,(-4633),(-4633),48632],#[11286,0,0,0,482,0,0,12305]],(-21),4096,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-36864),0,24576,36864,36864,24576,0,(-36864)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),(-35328),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110592),(-61440),(-24576),0,12288,12288,0,11863],#[(-122455),(-85591),(-61015),(-48727),(-36864),(-36864),(-49152),0]],(-21),(-35328),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-719557),(-718980),(-718906),(-718906),(-718906),(-717897),(-717897),(-717897)],#[(-1660),(-1660),(-1586),(-1009),(-1009),(-1009),0,0],#[714298,718488,715307,715307,720755,720755,715958,715958]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-821965),(-821244),(-820523),(-820523),(-819803),(-820523),(-820523),(-819803)],#[849764,815915,815915,829645,816636,815915,816636,845037],#[0,1799,0,0,721,1442,1442,721]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[273456,273456,264167,288743,288743,264167,277492,141287],#[58441,215752,83017,73728,171032,49152,0,(-73728)]],(-7),350256,2^60⟩,⟨EasternCensus.owner74,true,#[#[12247,0,0,(-11567),(-11567),(-26808),(-51384),(-74550)],#[63631,48390,48390,36823,188899,24576,0,(-9774)]],(-9),39895,2^60⟩),(⟨EasternCensus.owner75,false,#[#[648459,642832,638353,628113,633571,643811,640237,650477],#[(-7645),2595,(-979),9261,14719,4479,0,8470]],(-14),642832,2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,0,288,(-9952),(-9470),35694,1019,11259],#[207299,217539,217787,228027,228509,218269,218558,208318]],(-14),218557,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[1387225,1115440,1087852,1080525,1080525,1087852,1110380,1391261],#[(-52383),(-29855),7615,0,0,8192,(-28771),49358]],(-14),1080525,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,(-7327),(-7973),0,33066,0],#[52425,(-29855),7039,646,0,7397,(-29855),47697]],(-14),(-7327),2^60⟩),(⟨EasternCensus.owner77,false,#[#[81072,40672,20480,0,5458,20192,40672,83090],#[(-60824),0,(-19864),(-5130),328,(-20152),(-40344),(-60824)]],(-14),328,2^60⟩,⟨EasternCensus.owner77,true,#[#[767101,777595,757115,736635,737117,757115,777595,818572],#[68094,88574,109054,129052,129534,109054,88574,99068]],(-14),866169,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-2018),2843,(-7168),(-7794),(-2336),9952,(-2336),0],#[(-2018),318,(-11970),318,5776,5150,(-4862),0]],(-14),(-2019),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-1019),(-6641),5647,(-6641),(-6159),39293,(-6159),0],#[0,6159,(-6129),11160,8689,(-5647),6641,3067]],(-14),0,2^60⟩),(⟨EasternCensus.owner79,false,#[#[6667,0,18432,0,3749,(-14683),(-33115),(-14683)],#[21350,39782,21350,2918,117487,(-11765),6667,0]],(-14),6667,2^60⟩,⟨EasternCensus.owner79,true,#[#[398365,410897,392465,337169,355601,410897,429329,410977],#[0,(-18352),36944,55376,217651,55376,80,12612]],(-14),410977,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[223174,27588,(-1084),(-27539),(-23035),0,28672,226972],#[(-52729),(-51707),(-22528),0,4504,(-21951),(-50623),(-48931)]],(-14),(-23035),2^60⟩,⟨EasternCensus.owner81,true,#[#[1052373,1050630,1021958,1000653,1003844,1032029,1060701,1052149],#[818651,810099,848773,866956,870148,848842,820170,818428]],(-14),1870800,2^60⟩),(⟨EasternCensus.owner82,false,#[#[232450,61440,30720,0,577,34836,62524,88122],#[(-88122),(-62524),(-31297),(-20),0,(-30720),(-61440),(-84324)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-767248),(-794123),(-824843),(-854340),(-851149),(-818699),(-787422),(-771955)],#[771955,787979,824774,851149,854340,825131,794123,767248]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[112482,96098,79714,96098,79714,32768,56472,0],#[49152,106694,16384,0,(-46946),(-30562),(-46946),(-63330)]],(-14),49152,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-22782),0,16384,56472,70778,10980,33762,50146],#[0,22782,39166,22782,93560,33762,56545,72929]],(-14),50146,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254464,156080,508563,207647,534443,1288192,1225932,165296,3118080,156080,2227200,1225932,1225936,(-716299),1225933,(-1355124),3325952,1225934,1225932,1225933,4887552,1225933,604366,1225932,1451082,1225932,6974464,(-568585),1225937,462961,1225932,2124800,6773760,32768,1225932,445553,4849664,32768,5152768,32768,1225934,1471851,301603,32768,7275520,207647,1225934,446275,1037340,32768,1825347,535217,4963328,1225932,1225933,32768,8881152,32768,1225932,1708655,1225936],#[0,2840419,1925487,1536367,1537088,1935543,2831719,0,0,0,894143,601029,604220,0,1541999,0,1911761,894718,359584,131072,131072,359584,894718,1941224,0,600382,131072,0,0,131072,606508,1538097,1542823,600383,131072,0,0,131072,610454,1543842,1923599,895295,360448,131072,131072,360448,895295,0,0,1539825,895583,602113,605304,895583,1549562,2958819,0,2874504,0,1540401,1540884,1939339,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835755863166
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3192⟩),(5,⟨1,1,288⟩,⟨1,1,0⟩),(7,⟨1,1,3946⟩,⟨1,1,12288⟩),(8,⟨1,1,8756⟩,⟨1,1,4502⟩),(9,⟨1,1,11288⟩,⟨1,1,(-1656)⟩),(11,⟨1,1,288⟩,⟨1,1,0⟩),(13,⟨1,1,288⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m131,m131,m131,m131,m131,m131,m131,m131,m120,m131,m131,m2,m131,m117,m131,m131,m131,m131,m131,m53,m131,m131,m131,m4,m131,m131,m131,m131,m131,m5,m131,m131,m131,m131,m62,m7,m131,m131,m131,m89,m131,m87,m131,m131,m131,m131,m131,m10,m131,m131,m131,m131,m131,m131,m131,m9,m131,m131,m131,m12,m131,m131,m131,m131]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3192 #[0,(-11172),(-22344),(-33516),(-44688),(-55860),(-67032),(-78204),(-89376)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 288 #[0,(-1008),(-2016),(-3024),(-4032),(-5040),(-6048),(-7056)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-93658),(-99802),(-105946),(-112090),(-116810),(-122954),(-129098),(-135242),(-141386),(-146105),(-152249),(-158393),(-164537),(-170681),(-131444)]) (.tiny #[143360,133120,126976,116736,110592,100352,86016,71680,61440,55296,45056,38912,28672,14336,0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3946 #[0,(-13811),(-27622),(-41433),(-55244),(-69055)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8756 #[0,(-30646),(-61292),(-91938),(-122584)]) (.straight 1 4502 #[0,(-15757),(-31514),(-47271),(-63028)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 11288 #[0,(-39508),(-79016),(-118524),(-158032),(-197540)]) (.straight 1 (-1656) #[0,5796,11592,17388,23184,28980]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 288 #[0,(-1008),(-2016),(-3024),(-4032),(-5040)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 288 #[0,(-1008),(-2016),(-3024),(-4032)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-105892),(-42952),(-116079),(-53139),(-138276),(-130084),(-107803),(-99611),(-77330),(-69138),(-60946),(-38665),(-30473),(-8192),0]) (.tiny #[201265,179748,171556,150040,141848,120331,112139,90623,82431,60915,52723,31207,23015,8192,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-6402),(-6402),(-6402),(-6114),(-5538),(-5249),(-5249),(-4961),(-4673),(-4096),(-4096),(-3808),(-3520),(-3231),(-2654)]) (.straight 1 0 #[0,4633,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-721217),(-721217),(-721143),(-720566),(-720566),(-720566),(-720492),(-719915),(-719915),(-719915),(-718906),(-718906),(-718906),(-717897),(-717897)]) (.tiny #[27799,(-6050),(-6050),(-5329),(-5329),(-6050),(-5329),(-4608),(-4608),(-3888),(-4608),(-4608),(-3888),(-3167),25234]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart073451e930
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6f567e86f3
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,10,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-8729),(-6235),(-3741),(-1247),1247,3741,6235,8729]),(-66),12024,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-2296),(-1640),(-984),(-328),328,984,1640,2296]),(-48),(-328),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[401058,397638,390348,386927,383506,376217,372796,408017],#[(-372465),(-375885),(-383175),(-386596),(-393886),(-397307),(-404596),(-408017)],#[14336,8192,6144,0,(-7085),(-13229),(-23469),(-37805)]],(-6),23556,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-7442),(-17682),(-23826),(-34066),(-33691),(-50450),(-60690),(-70930)],#[10240,0,(-6144),46311,(-22528),(-32768),(-43008),(-53248)],#[10240,0,(-6144),(-12288),(-22528),(-36864),(-43008),(-44495)]],(-16),(-68882),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-7924),(-5660),(-3396),(-1132),1132,3396,5660,7924]),(-39),4932,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-11886),(-8490),(-5094),(-1698),1698,5094,8490,11886]),(-49),23610,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33579),(-23985),(-14391),(-4797),4797,14391,23985,33579]),(-40),52066,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19922),(-14230),(-8538),(-2846),2846,8538,14230,19922]),(-28),(-1596),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-43526),(-31090),(-18654),(-6218),6218,18654,31090,43526]),(-33),(-17266),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-30709),(-21935),(-13161),(-4387),4387,13161,21935,30709]),(-45),41019,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4354),(-258),3838,4406,8502,4406,0,(-4096)],#[4096,0,(-4406),(-310),258,4354,8450,16361]],(-12),4096,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-8515),(-8192),(-4096),0,376,4472,376,(-11127)],#[(-12987),(-8891),(-8515),(-4419),(-323),0,(-4096),30050]],(-10),(-8515),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[2296,1640,984,328,(-328),(-984),(-1640),(-2296)]),(-35),2232,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[2296,1640,984,328,(-328),(-984),(-1640),(-2296)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[13253,5061,1302,(-6890),0,8192,0,13253],#[0,8192,0,8192,15082,6890,61131,(-5061)]],(-14),8192,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-24576),0,8192,0,(-20362),16292,12406,17518],#[(-87230),(-82118),(-57542),0,(-57542),(-77904),(-53328),(-25492)]],(-14),(-69712),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[0,24576,32768,57344,81920,90112,114688,122880],#[0,24576,32768,78963,81920,90112,114688,122880],#[(-24576),0,8192,43409,57344,65536,90112,98304]],(-28),221184,2^60⟩,⟨EasternCensus.owner68,true,#[#[864576,844685,836493,811917,787341,808915,759258,734682],#[(-604788),(-629364),(-637556),(-636184),(-682023),(-706599),(-710106),(-734682)],#[0,(-24576),(-32768),(-52659),(-77235),(-101811),(-110003),(-129894)]],(-14),113510,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-424113),(-424113),(-426083),(-424770),(-424770),(-424770),(-424770),(-426739)],#[656,656,1969,1969,1969,0,0,1313],#[420674,420674,421987,421987,429533,420017,420017,425527]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[77716,77716,75090,75090,75090,74434,72465,72465],#[0,(-60743),(-61399),(-61399),(-61399),(-64025),(-64025),(-7365)],#[(-2269),(-14505),(-15162),(-376),0,(-17787),(-17787),(-2087)]],(-21),(-1),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[0,0,0,12288,18454,38119,(-24576),(-46908)],#[61440,278783,73728,73728,190397,61440,36864,0]],(-7),75264,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-98304),(-61440),(-36864),(-24576),35608,(-12288),0,0],#[0,(-24576),0,165213,12288,24576,24576,36864]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-761),(-761),13,13,13,788,788,788],#[32740,(-775),1969,0,0,0,775,37335],#[(-5396),(-643),(-4621),(-4621),0,0,(-801),(-801)]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1208),(-2639),(-2521),(-2521),(-2521),(-3177),(-3833),(-4490)],#[39567,0,0,118,(-1313),(-1969),(-1851),32202],#[1195,538,(-118),(-118),0,0,0,(-1549)]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-30376),(-5800),(-5800),33303,18776,(-5800),0,(-41625)],#[(-38319),78336,(-13743),37587,30434,(-8185),0,(-136623)]],(-7),(-16471),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-9397),0,24576,31915,28638,20937,(-3639),(-52791)],#[(-156698),(-164399),(-160337),12050,0,(-126364),(-150940),(-157286)]],(-9),(-132689),2^60⟩),(⟨EasternCensus.owner75,false,#[#[5387,(-16986),(-6746),(-16986),(-9439),801,0,10240],#[(-10240),0,(-801),9439,16986,6746,16986,6746]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,0,28857,(-9584),(-8551),1689,11929,15017],#[(-164973),(-161885),(-151645),(-138653),(-140373),(-150613),(-149957),(-160197)]],(-14),(-149957),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[1007308,726484,703956,706004,706004,704849,727377,704849],#[0,(-25390),0,(-4017),(-4017),(-1969),(-24497),0]],(-14),701987,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,2048,2048,893,23421,302695],#[(-100482),(-77954),(-51907),(-56581),(-56581),(-53877),(-77061),0]],(-14),(-54533),2^60⟩),(⟨EasternCensus.owner77,false,#[#[68717,23689,3209,(-6890),0,(-730),20407,68717],#[0,21136,41616,41454,47777,37678,17198,(-3282)]],(-14),40886,2^60⟩,⟨EasternCensus.owner77,true,#[#[72800,40960,20480,0,118,18511,39647,72982],#[0,21136,41616,60009,60127,39647,19167,(-1313)]],(-14),60127,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[21953,0,12288,0,7547,19835,14518,26806],#[(-12288),0,(-5317),6971,18614,2230,14518,6901]],(-14),14518,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-12288),(-7115),(-19403),(-18371),(-6083),6205,4777],#[0,(-1428),10860,27690,26228,11892,17065,4777]],(-14),4777,2^60⟩),(⟨EasternCensus.owner79,false,#[#[146822,73728,18432,0,66031,73728,55296,73728],#[(-36864),(-18432),(-36864),151338,36864,18432,0,(-55296)]],(-14),36864,2^60⟩,⟨EasternCensus.owner79,true,#[#[43362,36864,18432,(-36864),(-55296),0,18432,0],#[43362,24930,80226,98658,80226,61794,6498,0]],(-14),43362,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[0,8585,(-20087),(-48759),(-46496),(-19195),9477,4595],#[(-4595),(-9477),25937,46496,48759,20087,(-8585),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[25339,28672,0,(-26409),(-26409),3156,31828,20237],#[(-20237),(-31828),(-2263),26409,26409,0,(-28672),(-25339)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[76539,60547,30720,0,0,30720,61440,81134],#[(-81134),(-61440),(-28751),0,0,(-30720),(-60547),(-76539)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[81790,60547,30720,0,0,30720,61440,74425],#[(-74425),(-61440),(-30720),0,0,(-30720),(-60547),(-81790)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[132727,116343,87325,70941,21789,16384,0,(-29018)],#[50807,34423,5405,0,(-16384),(-65536),(-81920),(-110938)]],(-14),21789,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-32768),(-16384),0,49152,65536,51029,67413,83797],#[(-83797),(-67413),(-51029),(-65536),36151,0,16384,32768]],(-14),0,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,257657,156632,852307,191196,534083,1288192,604558,165848,3118080,156632,2227200,852307,1870673,(-194032),852308,182104,3325952,961271,581740,852305,4887552,472571,614086,911819,1364555,180218,6974464,285213,852311,465843,299012,2124800,6773760,32768,413410,448435,4849664,32768,5152768,32768,852308,1410735,249191,32768,7275520,191196,1193163,852307,1042461,32768,1954334,532181,4963328,503038,427966,32768,8881152,32768,376218,1423155,1299574],#[0,2831248,1930122,1539451,1539568,1936670,2875233,0,0,0,0,600678,600678,890997,1544320,0,1918461,895591,360448,131072,131072,358480,892309,1960188,0,600678,131072,0,0,131072,601571,1538795,1546157,600678,131072,0,0,131072,603834,1546342,1925250,893621,360448,131072,131072,361038,890341,0,0,1544700,892965,601571,601571,890997,1570134,3007576,0,2845205,0,1544045,1544421,1950628,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835755870334
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2494⟩),(5,⟨1,1,656⟩,⟨1,1,0⟩),(7,⟨1,1,2264⟩,⟨1,1,3396⟩),(8,⟨1,1,9594⟩,⟨1,1,5692⟩),(9,⟨1,1,12436⟩,⟨1,1,8774⟩),(11,⟨1,1,0⟩,⟨1,1,(-656)⟩),(13,⟨1,1,0⟩,⟨1,1,(-656)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m132,m132,m132,m132,m132,m132,m132,m132,m122,m132,m132,m2,m132,m117,m132,m132,m132,m132,m132,m53,m132,m132,m132,m4,m132,m132,m132,m132,m132,m5,m132,m132,m132,m132,m62,m7,m132,m132,m132,m89,m132,m87,m132,m132,m132,m132,m132,m10,m132,m132,m132,m132,m132,m132,m132,m9,m132,m132,m132,m12,m132,m132,m132,m132]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2494 #[0,(-8729),(-17458),(-26187),(-34916),(-43645),(-52374),(-61103),(-69832)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 656 #[0,(-2296),(-4592),(-6888),(-9184),(-11480),(-13776),(-16072)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[28593,25173,17883,14462,7172,3751,(-3538),(-6959),(-14248),(-17669),(-21090),(-28379),(-31800),(-35221),0]) (.tiny #[2798,(-7442),(-17682),(-23826),(-34066),(-40210),(-50450),(-60690),(-70930),(-77074),(-87314),(-93458),(-103698),(-113938),(-124178)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2264 #[0,(-7924),(-15848),(-23772),(-31696),(-39620)]) (.straight 1 3396 #[0,(-11886),(-23772),(-35658),(-47544),(-59430)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9594 #[0,(-33579),(-67158),(-100737),(-134316)]) (.straight 1 5692 #[0,(-19922),(-39844),(-59766),(-79688)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12436 #[0,(-43526),(-87052),(-130578),(-174104),(-217630)]) (.straight 1 8774 #[0,(-30709),(-61418),(-92127),(-122836),(-153545)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,0,0,0,0,0]) (.straight 1 (-656) #[0,2296,4592,6888,9184,11480]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0,0]) (.straight 1 (-656) #[0,2296,4592,6888,9184]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[0,24576,32768,57344,65536,90112,114688,122880,147456,155648,180224,204800,212992,237568,245760]) (.tiny #[259788,235212,215321,207129,182553,157977,138086,129894,105318,80742,77235,52659,28083,24576,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-423457),(-423457),(-425427),(-425427),(-424114),(-424114),(-424114),(-426083),(-426083),(-424770),(-424770),(-424770),(-426739),(-426739),(-425426)]) (.tiny #[77716,16973,16317,14347,13691,13691,13691,11065,11065,11065,10409,8440,8440,8440,65100]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[31979,(-1536),(-1536),(-762),(-762),(-762),(-761),13,13,13,788,788,788,1563,38123]) (.tiny #[38359,(-1208),(-2639),(-2639),(-2521),(-3952),(-4608),(-4490),(-4490),(-4490),(-5146),(-5803),(-6459),(-6341),27712]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137605+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart6f567e86f3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6477ec76fe
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,17,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7203,5145,3087,1029,(-1029),(-3087),(-5145),(-7203)]),(-58),(-2068),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-9786),(-6990),(-4194),(-1398),1398,4194,6990,9786]),(-66),13232,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1288),(-920),(-552),(-184),184,552,920,1288]),(-48),(-184),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[2048,0,3669,(-6571),(-16811),(-27051),(-23381),(-33621)],#[16811,6571,(-3669),0,(-1263),(-6571),(-16811),(-27051)],#[0,(-2048),(-4096),(-10240),(-16384),(-26624),(-40960),(-55296)]],(-6),(-3669),2^60⟩,⟨EasternCensus.owner34,true,#[#[387829,379637,371445,363253,355061,346869,338677,330485],#[24576,16384,8192,0,(-8192),(-16384),(-24576),(-32768)],#[126885,0,(-2048),(-8192),(-18432),(-32768),(-40960),51535]],(-16),346869,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-11886),(-8490),(-5094),(-1698),1698,5094,8490,11886]),(-39),6630,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-19446),(-13890),(-8334),(-2778),2778,8334,13890,19446]),(-49),37650,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33537),(-23955),(-14373),(-4791),4791,14373,23955,33537]),(-40),52006,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-20377),(-14555),(-8733),(-2911),2911,8733,14555,20377]),(-28),(-1726),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-30751),(-21965),(-13179),(-4393),4393,13179,21965,30751]),(-31),(-20429),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-33124),(-23660),(-14196),(-4732),4732,14196,23660,33124]),(-47),53588,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4096),0,37456,6648,10744,6648,2026,(-2070)],#[2070,(-2026),(-6648),(-2552),0,4096,8192,4308]],(-12),4096,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-9863),(-3912),184,0,1288,5384,1288,(-10193)],#[1137,5233,6521,6337,12288,16384,12288,0]],(-10),6521,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-644),(-460),(-276),(-92),92,276,460,644]),(-35),2468,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[644,460,276,92,(-92),(-276),(-460),(-644)]),(-35),2468,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-644),(-460),(-276),(-92),92,276,460,644]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[644,460,276,92,(-92),(-276),(-460),(-644)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[8192,0,8192,0,7155,15347,7155,9483],#[(-9483),(-7155),(-15347),(-7155),19090,(-8192),0,(-8192)]],(-14),0,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-24576),0,8192,0,553,8745,12841,8008],#[49044,(-4096),0,87213,8745,553,25129,54116]],(-14),8745,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-221184),(-196608),(-172032),(-163840),(-139264),(-131072),(-106496),(-98304)],#[(-24576),0,8192,32768,40960,65536,90112,98304],#[(-49152),(-12057),0,8192,32768,40960,65536,73728]],(-28),(-49152),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-81920),(-106496),27158,(-139264),(-146594),(-204800),(-138402),(-237568)],#[81920,57344,49152,24576,0,(-40960),(-49152),(-73728)],#[155648,131072,122880,133960,73728,32768,36559,0]],(-14),(-16384),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-553),(-553),(-1107),0,0,0,(-553),(-553)],#[0,(-553),553,553,553,0,0,1107],#[416501,406261,407368,407368,414891,406814,406814,420374]],(-21),410356,2^60⟩,⟨EasternCensus.owner70,true,#[#[922,922,0,0,0,0,0,(-922)],#[0,0,0,0,0,(-922),(-922),(-922)],#[7327,0,0,0,0,(-922),(-922),10056]],(-21),3174,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[13772,1484,1484,13772,13772,1484,(-23092),0],#[0,12288,12288,12288,0,(-12288),(-36864),(-73728)]],(-7),15308,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-14389),(-36864),(-12288),50578,0,0,0,36864],#[(-73728),(-36864),0,147864,36864,36864,36864,36864]],(-21),38400,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-345784),(-345969),(-346153),(-346338),(-346338),(-345416),(-345416),(-345600)],#[26071,(-1475),(-1660),(-738),(-738),(-922),0,0],#[341730,342652,342652,342652,343390,343390,343390,345603]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[29946,29946,30500,30500,29946,29946,30500,30500],#[0,(-33079),(-32526),(-32526),(-32526),(-33079),(-32526),(-4795)],#[2029,0,(-1475),(-2029),(-1475),(-1475),(-1475),(-2029)]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-27648),(-3072),(-3072),21504,21504,(-3072),(-10200),(-125952)],#[(-24576),77491,0,83160,78500,13110,(-49152),(-105988)]],(-7),0,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-25305),(-24576),8316,0,0,0,(-24576),(-65598)],#[(-155022),(-155022),(-155022),0,(-14467),(-119034),(-154293),(-203445)]],(-9),(-151950),2^60⟩),(⟨EasternCensus.owner75,false,#[#[12049,(-10240),0,(-10240),(-2901),7339,5126,15366],#[(-18267),(-8027),(-10240),0,9398,(-2901),7339,(-537)]],(-14),(-2901),2^60⟩,⟨EasternCensus.owner75,true,#[#[8398,(-1842),(-1473),(-11713),(-10240),0,10240,12418],#[(-159876),(-157699),(-147459),(-134422),(-135746),(-145986),(-145617),(-155857)]],(-14),(-147459),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,27435,1475,2048,2048,553,23081,45609],#[(-45609),(-23081),553,(-2048),(-2048),(-1475),(-22528),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-4669),17859,(-4669),(-1698),573,0,27435,0],#[57859,(-22528),0,(-573),1698,4669,(-17859),53064]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[443945,423465,404480,402801,409956,402820,423300,445971],#[0,20480,40960,33825,52979,39300,20315,(-165)]],(-14),443780,2^60⟩,⟨EasternCensus.owner77,true,#[#[0,20480,0,(-20480),0,(-553),19927,40407],#[0,20480,40960,40407,60887,40407,19927,40407]],(-14),40407,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-9244),3044,(-9244),154,12442,154,3317],#[9125,12288,0,12288,21686,9398,31517,26855]],(-14),12442,2^60⟩,⟨EasternCensus.owner78,true,#[#[3534,(-1473),10815,(-1473),0,12288,0,7554],#[3261,10815,(-1473),15660,14336,0,12288,9329]],(-14),10815,2^60⟩),(⟨EasternCensus.owner79,false,#[#[33792,(-32170),(-13738),(-32170),(-33433),(-35114),(-53546),(-35114)],#[(-986117),(-967685),(-986117),(-987798),(-989061),(-1007493),(-989061),(-1007493)]],(-14),(-1021231),2^60⟩,⟨EasternCensus.owner79,true,#[#[91466,73728,55296,0,(-18432),36864,55296,36864],#[(-36864),(-55296),0,18432,0,(-18432),(-73728),(-91466)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[26420,(-2252),(-30924),(-56849),(-53452),(-30370),(-1698),0],#[26420,28119,57897,79872,83269,57344,28672,0]],(-14),26420,2^60⟩,⟨EasternCensus.owner81,true,#[#[710408,707603,678931,657325,659596,686997,715669,909472],#[(-33932),(-5260),23412,50812,53083,31477,2805,0]],(-14),710408,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-247948),(-418282),(-449002),(-480644),(-480644),(-448449),(-417729),(-243340)],#[391454,417729,450477,480644,480644,449924,418282,396062]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[88821,61440,30720,0,2271,35389,66109,235336],#[(-84026),(-66109),(-28876),(-2271),0,(-30720),(-61440),(-88821)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-550831),(-567215),(-616367),(-607033),(-615225),(-656185),(-672569),(-721721)],#[0,(-16384),(-65536),(-81920),(-68796),(-105355),(-121739),(-170891)]],(-14),(-721722),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-24697),0,16384,24414,118438,89950,126630,143014],#[(-167710),(-131031),(-114647),(-65495),(-12593),(-41081),(-16384),0]],(-14),(-24697),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,259111,156200,856665,196724,542445,1288192,614713,165416,3118080,156200,2227200,856666,707148,155648,1305040,(-127190),3325952,950499,594282,147456,4887552,856666,618073,856665,1444022,856665,6974464,(-190067),856669,467997,362811,2124800,6773760,32768,382510,450589,4849664,32768,5152768,32768,856666,1489826,311057,32768,7275520,196724,1216489,856665,1059740,32768,858242,540722,4963328,856665,493514,32768,8881152,32768,856665,1440646,1325620],#[0,2820846,1920158,1531038,1531591,1929468,2884070,0,0,0,890012,597129,599400,889091,1536055,0,1906792,0,359896,131072,131072,359344,890197,1953680,0,596207,131072,0,0,131072,600876,1531960,1536754,596207,131072,0,0,131072,604272,1539483,1916980,890565,360448,131072,131072,360448,889643,0,0,1534725,890565,597682,599953,890011,1545910,2939531,0,2825503,0,1534910,1536198,1934117,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835755740286
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2058)⟩,⟨1,1,2796⟩),(5,⟨1,1,368⟩,⟨1,1,0⟩),(7,⟨1,1,3396⟩,⟨1,1,5556⟩),(8,⟨1,1,9582⟩,⟨1,1,5822⟩),(9,⟨1,1,8786⟩,⟨1,1,9464⟩),(11,⟨1,1,184⟩,⟨1,1,(-184)⟩),(13,⟨1,1,184⟩,⟨1,1,(-184)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m133,m133,m133,m133,m133,m133,m133,m133,m124,m133,m133,m2,m133,m117,m133,m133,m133,m133,m133,m53,m133,m133,m133,m4,m133,m133,m133,m133,m133,m5,m133,m133,m133,m133,m62,m7,m133,m133,m133,m89,m133,m87,m133,m133,m133,m133,m133,m10,m133,m133,m133,m133,m133,m133,m133,m9,m133,m133,m133,m12,m133,m133,m133,m133]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2058) #[0,7203,14406,21609,28812,36015,43218,50421,57624]) (.straight 1 2796 #[0,(-9786),(-19572),(-29358),(-39144),(-48930),(-58716),(-68502),(-78288)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 368 #[0,(-1288),(-2576),(-3864),(-5152),(-6440),(-7728),(-9016)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[18859,8619,(-1621),(-3669),0,(-10240),(-20480),(-30720),(-27051),(-37290),(-33622),(-43862),(-54102),(-50432),(-60672)]) (.straight 1 (-8192) #[0,387829,412405,420597]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3396 #[0,(-11886),(-23772),(-35658),(-47544),(-59430)]) (.straight 1 5556 #[0,(-19446),(-38892),(-58338),(-77784),(-97230)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9582 #[0,(-33537),(-67074),(-100611),(-134148)]) (.straight 1 5822 #[0,(-20377),(-40754),(-61131),(-81508)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 8786 #[0,(-30751),(-61502),(-92253),(-123004),(-153755)]) (.straight 1 9464 #[0,(-33124),(-66248),(-99372),(-132496),(-165620)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 184 #[0,(-644),(-1288),(-1932),(-2576),(-3220)]) (.straight 1 (-184) #[0,644,1288,1932,2576,3220]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 184 #[0,(-644),(-1288),(-1932),(-2576)]) (.straight 1 (-184) #[0,644,1288,1932,2576]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-245760),(-221184),(-212992),(-188416),(-180224),(-155648),(-131072),(-122880),(-98304),(-90112),(-65536),(-57344),(-32768),(-8192),0]) (.tiny #[0,(-24576),(-49152),(-57344),(-81920),(-122880),(-147456),(-155648),(-180224),(-204800),(-245760),(-253952),(-278528),(-286720),(-311296)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-553),(-1106),(-1107),(-1660),(-554),(-554),(-554),(-1107),(-1107),0,0,(-553),(-553),(-553),554]) (.tiny #[922,922,0,0,0,0,0,(-922),(-922),(-922),(-922),(-922),(-1844),(-1844),(-1844)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-319713),(-347259),(-347444),(-347629),(-347813),(-347998),(-347998),(-347076),(-347260),(-347260),(-346338),(-346338),(-346522),(-345600),(-345600)]) (.tiny #[29946,(-3133),(-3133),(-2580),(-2580),(-3133),(-3133),(-2580),(-2580),(-3133),(-3133),(-2580),(-2579),(-2026),25705]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137603+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart6477ec76fe
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5f1dead8d1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,12,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-9485),(-6775),(-4065),(-1355),1355,4065,6775,9485]),(-66),12888,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-2821),(-2015),(-1209),(-403),403,1209,2015,2821]),(-48),(-403),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[4944,0,(-3725),(-8669),(-13613),(-27949),(-32893),16233],#[(-4944),(-19015),(-33351),(-37076),(-42020),(-46964),(-51908),(-66244)],#[0,(-3725),(-8669),(-14813),(-25053),(-39389),(-53460),(-67796)]],(-6),(-35028),2^60⟩,⟨EasternCensus.owner34,true,#[#[12220,0,(-6144),(-16384),(-16384),(-36864),(-47104),(-57344)],#[(-745732),(-753992),(-762116),(-726097),(-782596),(-792836),(-803076),(-813316)],#[(-1385575),(-1417742),(-1419790),(-1425934),(-1436174),(-1450510),(-1464846),(-1425518)]],(-16),(-2229010),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-12740),(-9100),(-5460),(-1820),1820,5460,9100,12740]),(-39),6996,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-35133),(-25095),(-15057),(-5019),5019,15057,25095,35133]),(-40),54286,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-20279),(-14485),(-8691),(-2897),2897,8691,14485,20279]),(-28),(-1698),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-42441),(-30315),(-18189),(-6063),6063,18189,30315,42441]),(-33),(-16653),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-41),1536,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4096),0,4096,6825,10921,8128,4032,(-64)],#[0,(-4096),(-6890),21328,(-64),4032,8128,4032]],(-12),4031,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-45517),(-41421),(-37325),(-37322),(-35709),0,(-35709),(-45824)],#[0,4096,5709,5712,9808,13904,9808,27377]],(-10),(-31613),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-2821),(-2015),(-1209),(-403),403,1209,2015,2821]),(-35),2157,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-2821),(-2015),(-1209),(-403),403,1209,2015,2821]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[12490,4298,1008,(-7184),0,26242,0,18135],#[32507,4298,(-3894),4298,11482,3290,0,(-8192)]],(-14),4298,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-8192),0,8192,0,0,8192,13901,22093],#[(-8192),0,5709,74679,13901,5709,13901,67007]],(-14),13901,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[795049,959753,822961,842681,880094,859065,878785,886977],#[(-978905),(-959185),(-950993),(-931273),(-923081),(-914889),(-848433),(-886977)],#[(-926520),(-836874),(-898608),(-836825),(-870696),(-862504),(-842785),(-834593)]],(-28),(-926521),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-8192),(-31656),(-39848),(-63312),(-86775),(-94967),(-118431),(-141895)],#[8192,0,(-23464),(-46928),7082,(-78583),(-102047),(-110239)],#[8192,0,(-23464),(-799),(-55120),(-78583),(-102047),(-110239)]],(-14),(-125512),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-36800),(-36800),(-35993),(-33574),(-33574),(-33574),(-21286),(-32768)],#[(-3225),(-3225),(-806),0,0,0,0,59305],#[39760,29478,31897,44598,32704,32704,32704,51049]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,806,806,806,806,806,1613,1613],#[(-806),(-806),(-806),0,0,0,0,52854],#[17104,(-806),(-806),0,0,0,0,0]],(-21),4096,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[0,24576,49152,61440,82662,49152,24576,(-12288)],#[(-24576),0,24576,36864,36864,24576,0,(-32744)]],(-7),38400,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110028),(-67400),(-30536),(-5960),6328,12288,12288,0],#[(-61440),(-24576),0,162925,12288,0,5960,48588]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[13094,15513,15513,15513,16320,17932,17932,18739],#[(-2748),(-15513),(-15513),0,0,(-13094),(-11482),(-10675)],#[(-4838),(-1548),(-2419),(-2419),0,0,0,4838]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-3225),(-1613),0,0,0,0,8192,0],#[22006,0,0,14707,15513,0,1613,3225],#[5209,4919,0,0,1613,3225,3225,2419]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-505352),(-517152),(-485038),(-460462),(-460462),(-485038),(-534190),(-521159)],#[(-20315),131187,36376,36376,122717,0,(-49152),(-119387)]],(-7),(-477705),2^60⟩,⟨EasternCensus.owner74,true,#[#[13857,67725,(-24576),26398,0,0,(-24576),(-73728)],#[0,0,24576,159184,0,45157,(-38433),(-83235)]],(-9),3072,2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-100778),(-111018),(-110654),(-120894),(-113710),(-103470),(-105373),(-95133)],#[(-15884),(-5644),(-7547),2693,11924,(-364),0,(-10240)]],(-14),(-111018),2^60⟩,⟨EasternCensus.owner75,true,#[#[9515,(-725),0,(-10240),(-10240),0,2055,12295],#[(-534178),(-523938),(-521883),(-511643),(-511643),(-521883),(-521158),(-531398)]],(-14),(-521883),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[353216,386854,356441,355635,355635,351475,385113,351475],#[4160,(-18368),7386,0,0,7386,(-20109),2419]],(-14),355635,2^60⟩,⟨EasternCensus.owner76,true,#[#[282973,(-1613),(-24141),(-23334),(-23334),(-22528),0,(-22528)],#[168089,145561,168896,168896,168896,169702,147174,223798]],(-14),145561,2^60⟩),(⟨EasternCensus.owner77,false,#[#[55063,14496,(-5984),(-7184),0,(-8403),14496,59095],#[(-709400),(-686501),(-666021),(-674424),(-667240),(-668440),(-688920),(-709400)]],(-14),(-674424),2^60⟩,⟨EasternCensus.owner77,true,#[#[75004,54079,33599,13119,14732,33532,57305,77785],#[(-23705),68,20548,39347,40960,20480,0,(-20480)]],(-14),54079,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-5644),64,24326,(-9957),(-2773),32829,(-2773),0],#[(-2773),0,(-12288),0,7184,(-5104),(-2838),15594]],(-14),(-2774),2^60⟩,⟨EasternCensus.owner78,true,#[#[3951,0,39741,0,0,12288,0,6732],#[(-559134),(-552402),(-564690),(-552402),(-550354),(-564690),(-552402),(-556353)]],(-14),(-552402),2^60⟩),(⟨EasternCensus.owner79,false,#[#[96009,0,(-55296),(-73728),(-18432),0,2376,20808],#[(-2376),230219,18432,114992,92160,73728,55296,0]],(-14),18432,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-348740),(-367172),(-385604),(-440900),(-430352),(-375056),(-356624),(-319043)],#[0,18432,73728,92160,102708,84276,28980,10548]],(-14),(-338192),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[301296,308224,279552,254976,254976,279552,306483,311779],#[(-10483),(-5187),21744,46320,46320,21744,(-6928),0]],(-14),301296,2^60⟩,⟨EasternCensus.owner81,true,#[#[28195,23705,0,(-24576),(-23770),4032,32704,22986],#[(-22986),(-32704),(-806),23770,24576,0,(-23705),(-28195)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[17648,0,(-30720),(-61440),(-61440),(-30413),307,28131],#[(-89571),(-61747),(-30720),0,0,(-30720),(-61440),(-79088)]],(-14),(-61440),2^60⟩,⟨EasternCensus.owner82,true,#[#[154732,(-27018),(-54819),(-85539),(-84733),(-50787),(-18019),(-5209)],#[5209,20067,54013,84733,85539,54819,27018,0]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[83553,67169,49152,32768,16384,0,(-16384),(-34401)],#[67169,50785,32768,16384,0,(-16384),(-32768),(-50785)]],(-14),32768,2^60⟩,⟨EasternCensus.owner83,true,#[#[0,19616,36000,19616,37129,53513,73129,89513],#[(-36000),(-16384),0,17513,33897,17513,37129,53513]],(-14),53513,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,251882,156857,478515,207188,536486,985088,573715,166073,3118080,156857,2227200,858022,1761245,122880,478518,201229,3325952,478515,478515,478515,4887552,478515,609488,478518,1408424,478515,6974464,138000,478518,465235,358772,2124800,6773760,32768,399514,447827,4849664,32768,5152768,32768,478517,1486421,478515,32768,7275520,207188,478517,478516,478516,32768,478520,535511,4963328,510717,426442,32768,8881152,32768,459517,1591500,478519],#[0,2839977,1923903,1532447,1534059,1932033,2833963,0,0,0,890574,603853,0,891379,1538962,0,1912044,892992,358030,131072,131072,358030,894605,1942646,0,598886,131072,0,0,131072,607885,1537284,1542493,598886,131072,0,0,131072,610760,1545274,1922965,893798,360448,131072,131072,360448,894605,0,0,1542202,894604,602112,602918,894604,1552749,2999025,0,2869881,0,1543734,1543734,1941707,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835755867262
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2710⟩),(5,⟨1,1,806⟩,⟨1,1,0⟩),(7,⟨1,1,3640⟩,⟨1,1,12288⟩),(8,⟨1,1,10038⟩,⟨1,1,5794⟩),(9,⟨1,1,12126⟩,⟨1,1,0⟩),(11,⟨1,1,806⟩,⟨1,1,0⟩),(13,⟨1,1,806⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m134,m134,m134,m134,m134,m134,m134,m134,m128,m134,m134,m2,m134,m117,m134,m134,m134,m134,m134,m53,m134,m134,m134,m4,m134,m134,m134,m134,m134,m5,m134,m134,m134,m134,m62,m7,m134,m134,m134,m89,m134,m87,m134,m134,m134,m134,m134,m10,m134,m134,m134,m134,m134,m134,m134,m9,m134,m134,m134,m12,m134,m134,m134,m134]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2710 #[0,(-9485),(-18970),(-28455),(-37940),(-47425),(-56910),(-66395),(-75880)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 806 #[0,(-2821),(-5642),(-8463),(-11284),(-14105),(-16926),(-19747)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-14071),(-28407),(-33351),(-37076),(-42020),(-46964),(-61300),(-66244),(-69969),(-74913),(-79857),(-94193),(-99137),(-50011)]) (.tiny #[(-733512),(-745732),(-753992),(-762116),(-770376),(-782596),(-792836),(-803076),(-813316),(-819460),(-829700),(-839940),(-850180),(-860420),(-870660)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3640 #[0,(-12740),(-25480),(-38220),(-50960),(-63700)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 10038 #[0,(-35133),(-70266),(-105399),(-140532)]) (.straight 1 5794 #[0,(-20279),(-40558),(-60837),(-81116)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12126 #[0,(-42441),(-84882),(-127323),(-169764),(-212205)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 806 #[0,(-2821),(-5642),(-8463),(-11284),(-14105)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 806 #[0,(-2821),(-5642),(-8463),(-11284)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-183856),(-164136),(-155944),(-136224),(-128032),(-119840),(-100120),(-91928),(-72208),(-64016),(-55824),(-36104),(-27912),(-8192),0]) (.tiny #[0,(-23464),(-31656),(-55120),(-78584),(-86776),(-110240),(-133703),(-141895),(-165359),(-188823),(-197014),(-220478),(-243942),(-252134)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-40025),(-40025),(-40025),(-39218),(-36800),(-36800),(-36800),(-36800),(-35993),(-33574),(-33574),(-33574),(-32768),(-32768),26537]) (.tiny #[(-806),(-806),(-806),0,0,0,0,0,806,806,806,806,1613,1613,54467]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[10346,(-2419),(-2419),0,0,0,807,2419,2419,3226,4838,4838,5645,7257,8064]) (.tiny #[18781,(-3225),(-3225),(-1613),0,(-3225),(-1613),0,0,0,0,1613,0,1613,3225]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart5f1dead8d1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart555c7f0da7
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,41,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[6699,4785,2871,957,(-957),(-2871),(-4785),(-6699)]),(-58),(-1914),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-10395),(-7425),(-4455),(-1485),1485,4455,7425,10395]),(-66),13928,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-8008),(-5720),(-3432),(-1144),1144,3432,5720,8008]),(-48),(-1144),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[1162,830,498,166,(-166),(-498),(-830),(-1162)]),(-52),(-498),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-7),0,(-2048),27436,778,784,(-1264),1555],#[1264,(-784),(-2832),(-2826),(-7),0,(-2048),(-2041)],#[(-7),0,2048,0,(-6144),(-12288),(-22528),(-36864)]],(-6),(-2840),2^60⟩,⟨EasternCensus.owner34,true,#[#[31130,23347,17203,7782,0,(-7782),(-17203),(-8584)],#[38912,31130,23347,85794,7782,0,(-7782),(-17203)],#[65126,46694,40550,38502,32358,22118,7782,0]],(-16),54886,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-22946),(-16390),(-9834),(-3278),3278,9834,16390,22946]),(-39),11370,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-31304),(-22360),(-13416),(-4472),4472,13416,22360,31304]),(-49),59672,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[6699,4785,2871,957,(-957),(-2871),(-4785),(-6699)]),(-25),10149,2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-33152),(-23680),(-14208),(-4736),4736,14208,23680,33152]),(-47),53632,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-2334),0,(-2438),9850,13946,17675,13579,13021],#[4096,0,3729,16017,20113,17675,20009,15913]],(-12),17675,2^60⟩,⟨EasternCensus.owner61,true,#[#[370951,375047,374478,370382,373580,377676,373580,366603],#[(-7294),(-3198),0,(-4096),(-4665),(-569),(-4665),(-16953)]],(-10),370382,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-8008),(-5720),(-3432),(-1144),1144,3432,5720,8008]),(-35),1416,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[1162,830,498,166,(-166),(-498),(-830),(-1162)]),(-35),2394,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-8008),(-5720),(-3432),(-1144),1144,3432,5720,8008]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[1162,830,498,166,(-166),(-498),(-830),(-1162)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[8216,24,8216,24,0,8192,16384,24235],#[(-16043),(-8192),0,30486,8168,(-24),8168,(-24)]],(-14),8192,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-8192),0,(-1352),(-9544),(-9876),(-5302),1313,4186],#[(-475865),(-472992),(-466377),(-383005),(-462135),(-470327),(-471679),(-456143)]],(-14),(-471679),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-17528),76096,(-6731),(-4487),(-2244),0,8554,16746],#[(-541747),(-522114),(-525001),(-522757),(-520514),(-518270),(-509716),(-507473)],#[0,34262,16746,19351,54525,29787,79428,34274]],(-28),(-490727),2^60⟩,⟨EasternCensus.owner68,true,#[#[40960,32768,24576,0,(-24576),(-38191),(-46383),(-54575)],#[166494,141918,133726,178709,155259,70959,62767,54575],#[24576,0,(-8192),(-16384),13341,(-70959),(-79151),(-87343)]],(-14),103727,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-1244442),(-1240346),(-1239534),(-1234625),(-1233000),(-1233813),(-1228904),(-1228092)],#[731689,683773,688681,689494,694402,694402,695215,700123],#[542271,535314,540223,541035,565407,545944,546756,574308]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[61120,61933,60125,60938,60938,59130,59130,58135],#[0,(-62231),(-61419),(-61419),(-62414),(-62414),(-64221),(-8146)],#[995,(-812),0,0,(-663),(-995),(-2803),(-1990)]],(-21),(-1),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-12288),0,24576,36864,46333,24576,0,29055],#[(-147179),56898,(-110315),(-98027),0,(-110315),(-134891),(-171755)]],(-7),(-108779),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-365915),(-402813),(-378237),(-353661),(-341373),(-341373),(-353661),(-316797)],#[(-36864),0,36864,204960,73728,73728,61440,86016]],(-21),(-278397),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-3299),(-932),457,1845,6754,9121,9121,11899],#[0,(-23340),(-21952),(-17043),(-2484),(-14265),(-11899),31374],#[(-12325),(-7416),(-4639),0,0,2637,5752,19049]],(-21),(-12862),2^60⟩,⟨EasternCensus.owner72,true,#[#[799170,798473,798473,798220,797225,797225,797225,795977],#[0,(-696),(-1945),(-1945),(-1945),(-2940),(-3193),(-3193)],#[489602,491825,479044,477796,477796,477796,476846,476547]],(-21),1277683,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[5366,29942,56831,81407,81407,56831,38717,(-9755)],#[(-633829),(-538832),(-582364),(-557788),(-557788),(-576623),(-631516),(-647681)]],(-7),(-549350),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),0,24576,26721,17777,(-6799),(-27285),(-93688)],#[21285,(-42353),(-49152),(-24576),0,0,(-24576),(-73728)]],(-9),(-21504),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-8303),(-18543),(-8303),(-8086),0,31604,0,7716],#[(-26259),(-18543),(-28783),(-18543),(-10457),(-10240),0,(-10240)]],(-14),(-18543),2^60⟩,⟨EasternCensus.owner75,true,#[#[6012,9741,10572,332,0,31604,0,5653],#[0,5653,(-4587),7960,5321,(-4919),(-4088),(-359)]],(-14),5653,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[856568,885319,856568,865565,865565,863591,892341,863591],#[43755,(-23829),0,(-3275),(-3275),5721,(-16807),75129]],(-14),862289,2^60⟩,⟨EasternCensus.owner76,true,#[#[22528,0,(-20414),(-18440),(-18440),(-20414),2114,(-20414)],#[0,(-91715),(-67878),(-71162),(-71162),(-68873),(-89602),(-112130)]],(-14),(-89602),2^60⟩),(⟨EasternCensus.owner77,false,#[#[78019,39770,20480,0,8086,19336,39770,60250],#[(-181180),(-160700),(-140265),(-129015),(-120929),(-141409),(-160700),(-181180)]],(-14),(-120930),2^60⟩,⟨EasternCensus.owner77,true,#[#[581611,507343,518176,497696,498027,518130,538610,581253],#[(-40960),(-20480),0,20103,20434,(-46),10787,(-9693)]],(-14),518130,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[380808,368520,408772,372491,384539,396827,384539,396827],#[(-58837),(-46549),(-58837),(-46549),(-34502),(-42819),(-30531),(-42819)]],(-14),337989,2^60⟩,⟨EasternCensus.owner78,true,#[#[359,2040,2394,(-9894),(-10225),2063,(-10225),0],#[359,10584,(-1704),14939,12300,(-2036),(-1681),0]],(-14),358,2^60⟩),(⟨EasternCensus.owner79,false,#[#[55466,0,18432,0,57680,58176,76608,95040],#[(-76608),(-58176),(-39744),98027,18432,0,18432,0]],(-14),18432,2^60⟩,⟨EasternCensus.owner79,true,#[#[16598,0,(-18432),(-73728),(-70819),(-52387),(-33955),(-52387)],#[54845,(-21341),(-2909),15523,143427,0,(-55296),(-71894)]],(-14),(-55296),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[15506,(-13166),(-41838),(-62326),(-57418),(-34816),(-6144),0],#[0,6144,34816,57418,62326,41838,13166,(-15506)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[25049,27868,7380,(-21292),(-21292),1309,29981,16902],#[(-16902),(-29981),0,21292,21292,(-7380),(-27868),(-25049)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[33407,27039,(-3681),(-34401),(-29493),3341,34061,224301],#[(-64781),(-34061),0,29493,34401,3681,(-27039),(-33407)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-21757),(-52477),(-83197),(-83197),(-50363),(-19643),(-8146)],#[8146,19643,53713,83197,83197,52477,21757,0]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[16384,0,(-16384),(-6333),(-22717),(-6333),(-22717),(-71869)],#[30363,13979,(-35173),0,(-35173),(-25122),(-41506),(-57890)]],(-14),(-41506),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-37681),0,16384,32768,49152,65536,117846,112317],#[0,30397,46781,63165,79549,95933,133614,149998]],(-14),112317,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,263070,159247,507263,207211,533556,1288192,990559,168463,3118080,159247,2227200,848716,952174,(-1017227),990562,990559,3325952,990561,586073,990559,4887552,990559,990559,848327,1444348,169094,6974464,174018,990563,467429,990559,2124800,6773760,32768,395144,450021,4849664,32768,5152768,32768,990560,990561,241682,32768,7275520,207211,990558,990559,990561,32768,1780877,535002,4963328,990559,443981,32768,8881152,32768,492304,990561,1434767],#[0,2815477,1913232,1522914,1522913,1920814,2889499,0,0,0,885173,595168,595168,884177,1526871,0,1910767,889268,353915,131072,131072,352919,887277,1970069,0,595168,131072,0,0,131072,597282,1533989,1547045,600076,131072,0,0,131072,603835,1544362,1930432,0,360779,131072,131072,359783,892998,0,0,1555018,896613,602190,602190,895618,1568421,2959932,0,2834114,0,1554949,1554286,1939455,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250973636732615806
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1914)⟩,⟨1,1,2970⟩),(5,⟨1,1,2288⟩,⟨1,1,(-332)⟩),(7,⟨1,1,6556⟩,⟨1,1,8944⟩),(8,⟨1,1,12288⟩,⟨1,1,4096⟩),(9,⟨1,1,(-1914)⟩,⟨1,1,9472⟩),(11,⟨1,1,2288⟩,⟨1,1,(-332)⟩),(13,⟨1,1,2288⟩,⟨1,1,(-332)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m135,m135,m135,m135,m135,m135,m135,m135,m136,m135,m135,m2,m135,m117,m135,m135,m135,m135,m135,m53,m135,m135,m135,m4,m135,m135,m135,m135,m135,m5,m135,m135,m135,m135,m62,m7,m135,m135,m135,m89,m135,m87,m135,m135,m135,m135,m135,m10,m135,m135,m135,m135,m135,m135,m135,m9,m135,m135,m135,m12,m135,m135,m135,m135]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1914) #[0,6699,13398,20097,26796,33495,40194,46893,53592]) (.straight 1 2970 #[0,(-10395),(-20790),(-31185),(-41580),(-51975),(-62370),(-72765),(-83160)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2288 #[0,(-8008),(-16016),(-24024),(-32032),(-40040),(-48048),(-56056)]) (.straight 1 (-332) #[0,1162,2324,3486,4648,5810,6972,8134]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[1257,(-791),(-2839),(-2833),(-4880),(-4874),(-2055),(-2048),(-4096),(-4090),(-1271),(-1264),(-3312),(-3305),(-486)]) (.tiny #[70042,62259,54477,46694,38912,31129,21709,13927,6144,0,(-9421),(-17203),(-24985),(-34406),(-25787)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 6556 #[0,(-22946),(-45892),(-68838),(-91784),(-114730)]) (.straight 1 8944 #[0,(-31304),(-62608),(-93912),(-125216),(-156520)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-1914) #[0,6699,13398,20097,26796,33495]) (.straight 1 9472 #[0,(-33152),(-66304),(-99456),(-132608),(-165760)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 2288 #[0,(-8008),(-16016),(-24024),(-32032),(-40040)]) (.straight 1 (-332) #[0,1162,2324,3486,4648,5810]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 2288 #[0,(-8008),(-16016),(-24024),(-32032)]) (.straight 1 (-332) #[0,1162,2324,3486,4648]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-559275),(-539642),(-548478),(-546234),(-543991),(-541747),(-533193),(-525001),(-522758),(-520514),(-518270),(-509717),(-507473),(-498919),(-490727)]) (.tiny #[207454,182878,174686,166494,141918,111919,103727,95535,70959,46383,32768,24576,16384,8192,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-512753),(-560669),(-556573),(-555761),(-550853),(-550040),(-550040),(-545132),(-544319),(-539411),(-539411),(-538598),(-533690),(-532877),(-527969)]) (.tiny #[61120,(-1111),(-299),(-2106),(-1294),(-1294),(-3101),(-3101),(-4096),(-3284),(-3284),(-5091),(-5091),(-6086),49989]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-3299),(-26639),(-25251),(-22884),(-21495),(-20107),(-15198),(-14219),(-12831),(-10054),(-5145),(-5144),(-2778),0,43273]) (.tiny #[799170,798473,797225,796528,796528,796230,795280,795280,795280,794032,794032,794032,793037,792784,792784]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart555c7f0da7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart258a7cb6f6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,11,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7427),(-5305),(-3183),(-1061),1061,3183,5305,7427]),(-66),10536,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-4781),(-3415),(-2049),(-683),683,2049,3415,4781]),(-48),(-683),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[25941,21163,19115,14336,9557,4779,0,40277],#[11605,6827,2048,0,(-4779),(-9557),(-14336),(-19115)],#[32768,30720,32768,30720,24576,14336,0,(-14336)]],(-6),55978,2^60⟩,⟨EasternCensus.owner34,true,#[#[578689,566279,560135,549895,547847,530359,517950,497470],#[57748,48330,42186,31946,49857,9418,0,(-20480)],#[18432,0,(-6144),(-15562),(-25802),(-40138),(-58570),(-60618)]],(-16),547847,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-8960),(-6400),(-3840),(-1280),1280,3840,6400,8960]),(-39),5376,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-23555),(-16825),(-10095),(-3365),3365,10095,16825,23555]),(-49),45281,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-28616),(-20440),(-12264),(-4088),4088,12264,20440,28616]),(-28),(-4080),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-33),(-16896),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-19768),(-14120),(-8472),(-2824),2824,8472,14120,19768]),(-43),21304,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[456784,460880,464976,465659,469755,467634,463538,459442],#[(-108049),(-112145),(-114266),(-109488),(-109488),(-105392),(-101296),(-101125)]],(-12),355488,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-10191),(-5978),(-1882),(-5022),(-4096),0,(-4096),(-14921)],#[(-10191),(-6095),(-5169),(-8309),(-4096),0,(-4096),33036]],(-10),(-10191),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1792),(-1280),(-768),(-256),256,768,1280,1792]),(-35),2304,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[2989,2135,1281,427,(-427),(-1281),(-2135),(-2989)]),(-35),2133,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1792),(-1280),(-768),(-256),256,768,1280,1792]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[2989,2135,1281,427,(-427),(-1281),(-2135),(-2989)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[8192,0,(-3413),(-11605),(-3413),4779,4779,12971],#[(-8192),0,0,8192,16384,8192,4779,(-3413)]],(-14),4779,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-32768),(-8192),0,(-8192),(-28599),7485,4169,9728],#[(-425720),(-420161),(-395585),(-347377),(-395585),(-415992),(-391416),(-360240)]],(-14),(-415992),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-114688),(-90112),(-81920),(-57344),11137,(-24576),0,8192],#[(-196425),(-171849),(-163657),(-139081),(-114505),(-106313),(-81737),(-73545)],#[(-32768),(-8192),0,24576,49152,57344,81920,90112]],(-28),(-98121),2^60⟩,⟨EasternCensus.owner68,true,#[#[122275,103362,84449,65536,53191,0,(-18913),(-37826)],#[(-122275),(-141188),(-160102),(-179015),(-203591),(-244551),(-263464),(-282377)],#[18913,0,(-18913),(-37826),(-62402),(-103362),(-122275),(-141188)]],(-14),(-151910),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-3755),0,(-4949),(-1195),(-1195),(-1195),(-1195),(-2389)],#[2389,(-2560),1195,1195,3608,0,0,3755],#[8363,(-2560),1195,1195,1195,0,0,20651]],(-21),341,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-617309),(-617309),(-619869),(-619869),(-619869),(-620210),(-620210),(-622429)],#[0,0,(-341),(-341),1195,(-2901),(-2901),50005],#[638252,619015,618674,618674,618674,616114,616114,628061]],(-21),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-12288),0,24576,36864,39595,24576,0,(-36498)],#[(-12288),210765,24576,36864,36864,24576,0,(-36864)]],(-7),26112,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-318256),(-229621),(-256816),(-194345),(-219952),(-219952),(-219952),(-219952)],#[(-882278),(-845414),(-820838),(-643720),(-808550),(-808550),(-808550),(-783974)]],(-21),(-1026966),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-4608),(-731),(-2121),(-4535),(-658),(-585),(-585),(-585)],#[8363,(-2560),(-3950),(-73),(-73),(-73),0,22699],#[(-3950),(-73),0,0,0,3877,6554,8265]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1172568),(-1209797),(-1209724),(-1209724),(-1212357),(-1212284),(-1212211),(-1212284)],#[690720,653490,653490,669874,667314,650930,651003,680528],#[562647,556820,556820,554186,554260,554260,555844,552455]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-24576),0,0,24576,24576,0,8802,(-30281)],#[(-30671),(-6095),(-6095),42545,37937,(-6095),0,(-120271)]],(-7),(-3023),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-20139),(-20139),(-44715),(-36181),0,(-11605),(-36181),(-74874)],#[(-8533),16043,24576,148774,0,0,(-24576),(-16276)]],(-9),(-17067),2^60⟩),(⟨EasternCensus.owner75,false,#[#[485042,473339,480556,472364,482604,492844,491332,495794],#[(-4462),0,(-1512),8728,20504,10776,17993,7753]],(-14),491332,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),0,(-10240),(-11435),(-1195),9045,6022],#[46100,43076,53316,63556,62362,52122,62362,52122]],(-14),52121,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[919218,951913,919218,920754,920754,919218,947890,919218],#[46080,(-23723),0,(-2731),(-317),(-1195),(-23723),(-1195)]],(-14),918023,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,19968,0,1536,(-1024),0,22528,0],#[0,(-22528),2560,1024,(-1536),0,(-19968),0]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[654928,634375,614919,604850,613725,609629,630109,657586],#[(-20480),0,20480,16384,25259,15189,(-4267),(-24747)]],(-14),630108,2^60⟩,⟨EasternCensus.owner77,true,#[#[50639,23040,2560,(-17920),2560,0,21845,50688],#[0,21845,42325,39765,73314,39765,19285,(-1195)]],(-14),42325,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[448007,432208,434139,421851,431579,443867,446471,458759],#[0,12288,14892,27180,36908,24620,26551,25015]],(-14),458759,2^60⟩,⟨EasternCensus.owner78,true,#[#[25424,11088,13483,1195,0,12288,24576,31447],#[0,6871,19159,33495,30252,17964,20358,8070]],(-14),31446,2^60⟩),(⟨EasternCensus.owner79,false,#[#[36864,18432,0,(-18432),(-20480),0,18432,51265],#[0,18432,38912,112640,55296,36864,18432,0]],(-14),36864,2^60⟩,⟨EasternCensus.owner79,true,#[#[53489,(-3065),(-21497),(-39929),(-58361),(-18432),0,44211],#[8052,(-26690),13238,31670,13238,(-5194),(-23626),0]],(-14),(-26691),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-6388),4023,(-24649),(-51712),(-49298),(-25844),0,7948],#[(-7948),0,25844,49298,51712,24649,(-4023),6388]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[7778,4462,(-17627),(-44690),(-47250),(-20041),8631,0],#[613335,604704,633376,660585,658025,630962,608873,605557]],(-14),613335,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-534804),(-548457),(-578592),(-609312),(-610506),(-579786),(-552041),(-369598)],#[522589,552041,579786,611433,613847,578592,548457,534804]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[7778,(-20114),(-44105),(-74825),(-77385),(-46665),(-15945),152771],#[0,15945,46665,77385,78921,44105,20114,(-7778)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[167205,150821,123794,107410,91026,43410,27026,0],#[(-20921),0,(-64332),(-80716),(-128332),(-144716),(-161100),(-188126)]],(-14),(-20922),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-130056),(-109496),(-93112),(-76728),(-20528),(-36944),(-16384),0],#[(-60344),(-39783),(-23399),0,16384,32768,53328,69712]],(-14),(-60344),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254575,157697,1066162,197231,544629,985088,1066163,166913,3118080,157697,2227200,843946,1015605,(-465415),1066163,(-1027013),3325952,946485,1066163,1066162,4887552,1066164,1066162,860311,1384673,151918,6974464,(-403634),1066165,467457,360107,2124800,6773760,32768,1066162,450049,4849664,32768,5152768,32768,1066163,1066170,307029,32768,7275520,197231,1066163,1066162,1066164,32768,1066167,535379,4963328,1066162,1066162,32768,8881152,32768,1066162,1574274,1252597],#[0,2836857,1926069,1532075,1532148,1928679,2858128,0,0,0,890368,0,603575,887808,1537609,0,1916195,894464,358912,131072,131072,356352,891563,1958230,0,599552,131072,0,0,131072,603722,1534294,1544486,601966,131072,0,0,131072,606282,1544534,1923876,893270,360448,131072,131072,360448,890368,0,0,1545212,892928,602112,599552,890368,1558161,2998565,0,2863157,0,1546414,1544367,1956034,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835755869310
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2122⟩),(5,⟨1,1,1366⟩,⟨1,1,0⟩),(7,⟨1,1,2560⟩,⟨1,1,6730⟩),(8,⟨1,1,12288⟩,⟨1,1,8176⟩),(9,⟨1,1,12288⟩,⟨1,1,5648⟩),(11,⟨1,1,512⟩,⟨1,1,(-854)⟩),(13,⟨1,1,512⟩,⟨1,1,(-854)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m137,m137,m137,m137,m137,m137,m137,m137,m126,m137,m137,m2,m137,m117,m137,m137,m137,m137,m137,m53,m137,m137,m137,m4,m137,m137,m137,m137,m137,m5,m137,m137,m137,m137,m62,m7,m137,m137,m137,m89,m137,m87,m137,m137,m137,m137,m137,m10,m137,m137,m137,m137,m137,m137,m137,m9,m137,m137,m137,m12,m137,m137,m137,m137]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2122 #[0,(-7427),(-14854),(-22281),(-29708),(-37135),(-44562),(-51989),(-59416)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1366 #[0,(-4781),(-9562),(-14343),(-19124),(-23905),(-28686),(-33467)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[37546,32768,27989,23211,21162,16384,11605,6826,2048,0,(-4779),(-9558),(-14336),(-19115),21162]) (.tiny #[636437,624027,614609,607643,598225,588107,575697,555218,545799,539655,529415,527367,506888,497470,476990]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2560 #[0,(-8960),(-17920),(-26880),(-35840),(-44800)]) (.straight 1 6730 #[0,(-23555),(-47110),(-70665),(-94220),(-117775)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 8176 #[0,(-28616),(-57232),(-85848),(-114464)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 5648 #[0,(-19768),(-39536),(-59304),(-79072),(-98840)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 512 #[0,(-1792),(-3584),(-5376),(-7168),(-8960)]) (.straight 1 (-854) #[0,2989,5978,8967,11956,14945]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 512 #[0,(-1792),(-3584),(-5376),(-7168)]) (.straight 1 (-854) #[0,2989,5978,8967,11956]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-311113),(-286537),(-278345),(-253769),(-245577),(-221001),(-196425),(-188233),(-163657),(-155465),(-130889),(-106313),(-98121),(-73545),(-65353)]) (.tiny #[0,(-18913),(-37827),(-56740),(-81316),(-122276),(-141189),(-160102),(-179015),(-203591),(-244551),(-263464),(-282377),(-301290),(-320203)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-1366),(-6315),(-2560),(-7509),(-3755),(-3755),(-3755),(-4949),(-4949),(-1195),(-1195),(-1195),(-2389),(-2389),1366]) (.tiny #[(-617309),(-617309),(-619869),(-619869),(-620210),(-620210),(-620210),(-622770),(-622770),(-622770),(-623111),(-623111),(-625330),(-625330),(-572424)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[3755,(-7168),(-8558),(-4681),(-7095),(-8485),(-4608),(-4608),(-4608),(-4535),(-658),(-658),(-658),(-585),22114]) (.tiny #[(-481848),(-519078),(-556307),(-556307),(-556234),(-558867),(-558867),(-558794),(-558794),(-561427),(-561354),(-561281),(-561354),(-561281),(-531756)]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart258a7cb6f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd978ba2b1a
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-66),10240,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-6300),(-4500),(-2700),(-900),900,2700,4500,6300]),(-48),(-900),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-1519),(-1085),(-651),(-217),217,651,1085,1519]),(-52),651,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[2048,0,(-2048),(-8192),(-10240),(-16384),(-26624),(-34816)],#[34816,34816,26624,24576,24576,16384,8192,0],#[18432,16384,14336,8192,6144,0,(-10240),(-24576)]],(-6),45056,2^60⟩,⟨EasternCensus.owner34,true,#[#[873885,865724,859580,851419,843258,835097,826936,820792],#[22466,14305,6144,0,(-8161),(-16322),(-24483),(-32644)],#[22466,14305,8161,0,(-8161),(-16322),(-24483),(-22435)]],(-16),849433,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-6300),(-4500),(-2700),(-900),900,2700,4500,6300]),(-39),4236,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-9121),(-6515),(-3909),(-1303),1303,3909,6515,9121]),(-49),18475,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-24871),(-17765),(-10659),(-3553),3553,10659,17765,24871]),(-28),(-3010),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[13139,9385,5631,1877,(-1877),(-5631),(-9385),(-13139)]),(-35),12798,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩)),((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-4781),(-3415),(-2049),(-683),683,2049,3415,4781]),(-35),1877,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-4781),(-3415),(-2049),(-683),683,2049,3415,4781]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[155,(-8037),(-15780),(-23972),(-15780),(-7588),0,8192],#[(-49158),26418,(-33378),(-25186),29938,(-25186),(-32929),(-41121)]],(-14),(-40966),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-16384),(-8192),0,(-5803),(-6175),3772,11964,20156],#[(-90595),(-82403),(-72456),0,(-64636),(-70439),(-62247),(-54055)]],(-14),(-70439),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-16347),0,16347,132330,49040,57232,73579,81771],#[(-16347),0,16347,32694,49040,57232,73579,81771],#[(-40308),(-23962),(-15770),577,16924,33271,49617,57809]],(-28),123233,2^60⟩,⟨EasternCensus.owner68,true,#[#[376534,365273,485022,329436,316976,305715,334545,269878],#[(-376534),(-401110),(-412371),(-423632),(-436092),(-460668),(-471929),(-483190)],#[0,(-24576),(-35837),(-4448),(-29924),(-84134),(-92326),(-106656)]],(-14),(-123040),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[34040,39005,35406,40370,40370,40370,40557,41736],#[0,(-50797),(-45832),(-44653),(-44466),(-44466),(-44466),(-39502)],#[9775,0,4965,19766,24545,6330,6330,31992]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-899485),(-898988),(-898988),(-898119),(-898119),(-898119),(-897623),(-897623)],#[(-869),(-869),0,0,496,496,496,55948],#[893527,893527,894396,894892,894892,894892,894892,895761]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-61440),(-24576),0,12288,28616,0,(-24576),(-61440)],#[(-19205),17659,42235,54523,124717,42235,17659,0]],(-7),(-5381),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-28802),0,29317,98949,107172,66181,53893,85755],#[(-105590),(-68726),(-36864),(-12288),0,64456,(-12288),17029]],(-21),55429,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-13902),(-6330),(-6330),(-3165),0,0,0,3165],#[0,3165,6330,21597,22652,9495,9495,17067],#[(-9495),(-6330),0,0,4406,4406,4406,12660]],(-21),4607,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-171),(-109),(-109),(-109),388,1195,1257,1257],#[0,0,807,1303,1365,1365,1365,19952],#[(-6361),0,(-5865),(-5865),(-5803),(-4996),1365,(-4499)]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-24576),0,36647,61223,61223,36647,(-12505),(-15019)],#[(-85799),40853,(-24576),0,0,(-24576),(-73728),(-57482)]],(-7),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-50255),(-50255),16770,18973,18973,4482,0,(-69246)],#[(-54737),(-69229),(-24576),95263,0,0,(-24576),(-73728)]],(-9),(-47184),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[743916,757056,767296,757056,763789,774029,763789,763327],#[339726,339264,329024,339264,345997,335757,348897,359137]],(-14),1103053,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,7165,17405,7165,5179,15419,5179,5554],#[0,375,(-9865),375,(-1610),(-11850),(-1610),5554]],(-14),5554,2^60⟩),(⟨EasternCensus.owner76,false,#[#[243309,(-22528),(-50828),(-54241),(-54055),(-50641),(-28113),265464],#[5585,28113,60199,54055,54241,61564,28300,0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[45056,22528,0,(-3413),(-2917),496,28796,496],#[82385,(-496),27493,25445,25941,27989,0,(-22528)]],(-14),22528,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[35330,14850,0,(-20480),(-37143),(-16663),31516,82930],#[(-48179),0,20480,56483,62915,3817,(-11033),(-31513)]],(-14),3817,2^60⟩,⟨EasternCensus.owner77,true,#[#[99472,36675,(-3783),(-24263),(-18925),0,49545,79023],#[(-12870),48801,57155,76080,85948,60937,40457,0]],(-14),57154,2^60⟩),(⟨EasternCensus.owner78,false,#[#[743571,748291,743744,731456,738189,750477,745930,758218],#[298179,310467,305920,320256,324942,312654,308106,312826]],(-14),1056397,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-12288),(-1038),(-13326),(-15312),(-3024),(-6734),5554],#[(-6592),5696,1986,14274,14336,0,11250,(-1038)]],(-14),(-1038),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-26006),(-44438),(-62870),(-20314),(-8460),(-18432),0,18432],#[(-62870),(-44438),(-26006),56292,0,38026,0,(-18432)]],(-14),(-44438),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-18432),0,(-2600),(-19822),(-19760),(-2804),15042,(-3390)],#[(-182450),(-200882),(-183037),0,(-4065),(-183240),(-185840),(-167408)]],(-14),(-185841),2^60⟩),(⟨EasternCensus.owner81,false,#[#[230524,38416,9744,(-18618),(-17563),15143,38602,43101],#[(-43101),(-38602),0,17563,18618,1365,(-38416),(-20945)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[1158774,1165073,1136401,1108908,1109405,1137766,1166438,1195110],#[(-30037),(-1365),33140,55668,56165,33637,0,6299]],(-14),1165073,2^60⟩)))
def axisTuples5:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[72327,93184,16384,0,5429,(-58256),(-5930),(-82838)],#[24582,8198,0,(-16384),(-21827),(-74640),(-91024),(-130583)]],(-14),(-58256),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-102026),(-85642),(-69258),(-85642),915,(-45103),(-16384),0],#[0,28719,45103,69258,85642,69258,85642,102026]],(-14),0,2^60⟩)
def bank10:Tariff:=.two ⟨9,49,#[19,29,39,59],#[0,(-290337),(-301956),(-314244),(-314616),(-310520),(-314616),0,0,0,(-297860),(-293764),(-213613),(-300573),(-304669),0,(-273687),(-297860),(-116550),2669,2234,(-117853),(-300573),(-312861),0,(-293764),1303,213861,213426,0,(-218081),(-310520),(-306735),(-218019),(-496),212061,211627,(-1800),(-294136),(-306424),(-300873),(-298543),(-294447),(-2731),(-3165),(-294136),(-298232),0,0,(-300873),(-302639),(-298543),(-302639),(-306424),(-310520),(-322808),0,(-304969),0,(-302639),(-306735),(-310831),0,0],#[0,(-677592),(-681688),(-669117),(-679357),(-683453),(-687549),0,0,0,(-685784),(-370967),(-380773),(-677592),(-681688),0,(-690190),(-693976),(-193477),(-689880),(-677592),(-198563),(-677592),(-646653),0,(-402902),(-702850),245845,235543,(-34793),(-396234),(-693976),(-683753),(-410948),(-37939),237613,227311,(-43025),(-402666),(-694109),(-673806),(-669710),(-178117),0,(-10302),(-690562),(-702850),0,0,(-665614),(-665986),(-368747),(-378553),(-693990),(-706278),(-726758),0,(-636273),0,(-674178),(-686466),(-698086),0,0],2,4,(-980231)⟩
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,705209,42977,149504,(-13343),292926,18280,0,0,0,16353,(-18463),(-17967),16849,(-12440),0,51169,20449,(-10085),19456,19456,(-10085),34444,(-23242),0,(-20077),19456,142336,142336,19456,(-17967),160365,0,(-18277),19456,142336,(-140660),19456,(-16167),168464,287589,(-5151),(-18277),19456,19456,(-4686),23180,0,0,(-1817),23180,(-18277),(-17780),23180,187847,855740,0,28903,0,12443,10861,(-17780),0,0],#[0,1238163,953633,879067,879129,846764,861024,0,0,0,876988,907708,908204,877484,891744,0,844654,881084,981622,1076699,1076699,981622,895078,1005943,0,907708,1076699,1265115,1265115,1076699,908204,889927,892472,907894,1076699,1265115,1265115,1076699,910004,898026,951616,882449,985718,1076699,1076699,987021,883814,0,0,902367,883814,907894,908390,883814,917409,808038,0,871647,0,903270,901284,846950,0,0],0,0,889927⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256559,158565,1344987,189471,535319,385910,298761,167780,3118080,158564,2227200,837755,1344987,(-702100),1344987,184057,3325952,967261,1344987,91851,4887552,463024,1344987,791635,1367675,1344988,6974464,205826,925799,464587,312755,2124800,6773760,32768,419809,447179,4849664,32768,5152768,32768,1344988,1344990,384342,32768,7275520,189471,483788,1344987,1344986,32768,1657534,531798,4963328,501760,427722,32768,8881152,32768,1344988,1530524,1344988],#[0,2848439,1924933,1530880,1530942,1928253,2881127,0,0,0,889825,601056,601553,890321,1543557,0,1917797,893921,355483,131072,131072,355483,907914,1977243,0,601057,131072,0,0,131072,601553,1541741,1544286,601243,131072,0,0,131072,603352,1549840,1922918,895286,359581,131072,131072,360882,896651,0,0,1554182,896652,601243,601740,896652,1569222,2998970,0,2842794,0,1555086,1553100,1942888,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank10,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank12,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank14,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank20,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank24,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank28,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank30,bank31,(Tariff.axes axisTuples5.1 axisTuples5.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446741874686149631,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4250975835755871358
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(5,⟨1,1,1800⟩,⟨1,1,434⟩),(7,⟨1,1,1800⟩,⟨1,1,2606⟩),(8,⟨1,1,12288⟩,⟨1,1,7106⟩),(9,⟨1,1,(-3754)⟩,⟨1,1,0⟩),(11,⟨1,1,1366⟩,⟨1,1,0⟩),(13,⟨1,1,1366⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=8 → s≠10 ∧ s≠11 ∧ s≠12 ∧ s≠13 ∧ s≠17 ∧ s≠41) → chart.extra i s=true:=by
 have blocked8:∀s:Cell,s≠10 ∧ s≠11 ∧ s≠12 ∧ s≠13 ∧ s≠17 ∧ s≠41 → chart.extra 8 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠8 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h8
 by_cases eq8:i=8
 · subst i; exact blocked8 s (h8 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq8) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m138,m138,m138,m138,m138,m138,m138,m138,m139,m138,m138,m2,m138,m117,m138,m138,m138,m138,m138,m53,m138,m138,m138,m4,m138,m138,m138,m138,m138,m5,m138,m138,m138,m138,m62,m7,m138,m138,m138,m89,m138,m87,m138,m138,m138,m138,m138,m10,m138,m138,m138,m138,m138,m138,m138,m9,m138,m138,m138,m12,m138,m138,m138,m138]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1800 #[0,(-6300),(-12600),(-18900),(-25200),(-31500),(-37800),(-44100)]) (.straight 1 434 #[0,(-1519),(-3038),(-4557),(-6076),(-7595),(-9114),(-10633)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[36864,34816,28672,26624,24576,18432,8192,0,0,(-8192),(-10240),(-10240),(-18432),(-26624),(-34816)]) (.tiny #[896351,888190,880029,871868,865724,857563,849402,841241,833080,826936,818775,810614,802453,794292,788148]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1800 #[0,(-6300),(-12600),(-18900),(-25200),(-31500)]) (.straight 1 2606 #[0,(-9121),(-18242),(-27363),(-36484),(-45605)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 7106 #[0,(-24871),(-49742),(-74613),(-99484)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-3754) #[0,13139,26278,39417,52556,65695,78834]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
BoundBooks.ordinary 10 bank10,
PrefixBooks.axes 11 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 1366 #[0,(-4781),(-9562),(-14343),(-19124),(-23905)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1366 #[0,(-4781),(-9562),(-14343),(-19124)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[(-32694),(-16347),0,16347,32693,40885,57232,65424,81771,98118,114464,130811,139003,155350,163542]) (.tiny #[0,(-24576),(-35837),(-47098),(-71674),(-84134),(-95395),(-106656),(-131232),(-143692),(-154953),(-166214),(-190790),(-202051),(-213312)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[34040,(-16757),(-11792),(-15391),(-10427),(-10427),(-10427),(-10240),(-9061),(-4096),(-4096),(-4096),(-3909),(-2730),2234]) (.tiny #[(-900354),(-900354),(-899857),(-899857),(-898989),(-898989),(-898989),(-898492),(-898492),(-897623),(-897623),(-897623),(-897127),(-897127),(-841675)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-13902),(-10737),(-7572),(-3165),0,(-4407),(-4407),3165,3165,6330,9495,9495,9495,12660,20232]) (.tiny #[(-171),(-171),(-109),(-109),(-109),388,1194,1256,1256,1256,1753,2560,2622,2622,21209]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.ordinary 31 bank31,
PrefixBooks.axes 32 axisTuples5.1 axisTuples5.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartd978ba2b1a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad8c364bf3
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,10,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-66),10240,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-2737),(-1955),(-1173),(-391),391,1173,1955,2737]),(-54),1955,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-46),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[22358,16214,6144,0,(-6144),(-16214),(-23666),(-31119)],#[(-22358),(-29810),(-39880),(-46024),(-52168),(-60929),(-68382),(-75835)],#[16214,10070,0,23831,(-8192),(-18432),(-32768),(-48242)]],(-6),(-15474),2^60⟩,⟨EasternCensus.owner34,true,#[#[740547,735493,729349,719109,712965,707910,697670,740547],#[32638,27583,21439,11199,70076,0,(-10240),(-20480)],#[(-118654),(-137086),(-139134),(-145278),0,(-167675),(-173819),(-158704)]],(-16),579975,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-10948),(-7820),(-4692),(-1564),1564,4692,7820,10948]),(-45),15612,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-5474),(-3910),(-2346),(-782),782,2346,3910,5474]),(-43),7010,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33362),(-23830),(-14298),(-4766),4766,14298,23830,33362]),(-40),51756,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-24108),(-17220),(-10332),(-3444),3444,10332,17220,24108]),(-28),(-2792),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-33),(-16896),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-32907),(-23505),(-14103),(-4701),4701,14103,23505,32907]),(-45),43845,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4468),(-372),(-4096),0,4096,1378,(-2718),(-6814)],#[4096,0,(-2718),1378,53397,1750,5846,12698]],(-12),1378,2^60⟩,⟨EasternCensus.owner61,true,#[#[0,4096,4468,8564,8564,12660,8564,1750],#[3724,7820,7820,11916,12288,16384,12288,0]],(-10),16384,2^60⟩),(⟨EasternCensus.owner67,false,#[#[406705,398513,374346,382538,374346,349770,341578,390730],#[26754,8192,0,43045,(-32768),(-24576),18562,(-56934)]],(-14),349770,2^60⟩,⟨EasternCensus.owner67,true,#[#[0,(-8192),0,(-8192),(-21821),(-13629),(-9533),0],#[(-12288),(-4096),0,74808,0,(-13629),(-5437),(-13629)]],(-14),(-13629),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-98304),(-73728),(-65536),(-40960),(-32768),(-24576),0,8192],#[98304,122880,131072,155648,172032,172032,196608,204800],#[(-45912),0,(-13144),11432,19624,27816,52392,60584]],(-28),167080,2^60⟩,⟨EasternCensus.owner68,true,#[#[66281,41705,33513,8937,0,(-23831),(-48407),(-56599)],#[139264,114688,106496,137179,57344,32768,24576,0],#[24576,0,(-8192),(-32768),4841,(-81920),(-90112),(-114688)]],(-14),74473,2^60⟩),(⟨EasternCensus.owner70,false,#[#[1072026,1072026,1068777,1068777,1068777,1068777,1068777,1065528],#[863493,863493,863493,866388,863493,860244,860244,922875],#[15295,0,0,0,7485,(-3249),(-3249),18423]],(-21),1933117,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,(-3249),(-3249),(-3249),(-3249),(-6498),(-6498)],#[3249,0,0,0,0,(-3249),(-3249),(-3249)],#[787391,776453,776453,776453,776453,773204,773204,791747]],(-21),774051,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-36864),(-24576),(-12288),0,1341,62530,(-36864),(-66275)],#[(-24576),(-12288),0,12288,12288,0,(-24576),(-61440)]],(-7),(-23040),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110592),(-73728),23726,(-12288),0,0,12288,12288],#[(-73728),(-36864),(-12288),136248,0,12288,12288,49152]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[1037880,1037880,1037880,1037880,1037880,1037880,1037880,1037880],#[0,0,0,18432,0,0,0,0],#[0,4878,0,0,3128,0,2346,3128]],(-21),1042488,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[16496,0,0,0,18432,0,0,16496],#[714947,714947,714947,714947,714947,714947,714947,714947]],(-21),719555,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[0,0,(-2681),16980,16980,(-7596),(-56748),(-18767)],#[(-19661),0,0,(-2681),36045,(-27257),(-15863),(-115079)]],(-7),391,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-65126),0,(-40550),(-43455),(-45019),(-50679),(-75255),(-76074)],#[(-345274),(-350934),(-352498),(-355402),(-224684),(-325762),(-355402),(-358102)]],(-9),(-392881),2^60⟩),(⟨EasternCensus.owner75,false,#[#[5139,0,10240,0,7485,17725,7485,8266],#[(-782),0,(-10240),0,9533,(-2755),19996,2346]],(-14),7484,2^60⟩,⟨EasternCensus.owner75,true,#[#[633791,633009,643249,633009,633009,643249,633009,638147],#[215999,221137,210897,221137,221137,210897,221137,220355]],(-14),854146,2^60⟩)),((⟨EasternCensus.owner76,false,#[#[1072156,1100828,1072156,1075768,1075768,1072156,1094684,1072156],#[(-3128),(-82627),(-60099),(-62147),(-63711),(-60099),(-82627),0]],(-14),1012057,2^60⟩,⟨EasternCensus.owner76,true,#[#[304780,22528,0,3612,3612,0,28672,0],#[1033095,955159,977687,974075,974075,977687,955159,932631]],(-14),977687,2^60⟩),(⟨EasternCensus.owner77,false,#[#[20480,0,(-29082),(-24241),(-17538),(-31427),(-10947),18134],#[10947,31427,51907,94394,44721,49562,29082,0]],(-14),20480,2^60⟩,⟨EasternCensus.owner77,true,#[#[837623,820084,799604,779124,799604,785603,820866,841979],#[1443,36706,57186,43185,63665,43185,22705,5167]],(-14),842789,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[8453,(-2607),(-10612),(-19773),(-12288),0,(-12288),0],#[0,12288,0,12288,19773,10612,2607,9979]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[7931,3053,7931,(-4357),(-15937),(-3649),0,12288],#[176063,188351,192000,204288,194755,180419,185297,182467]],(-14),188350,2^60⟩),(⟨EasternCensus.owner79,false,#[#[126957,0,(-18432),(-73728),(-18432),0,18432,36864],#[(-119380),(-100948),(-82516),(-27220),0,(-27220),(-82516),(-100948)]],(-14),(-82516),2^60⟩,⟨EasternCensus.owner79,true,#[#[428479,367039,348607,293311,274879,330175,348607,394612],#[(-50644),(-55296),0,18432,0,(-18432),(-73728),(-92160)]],(-14),293311,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[27480,34816,6144,(-20964),(-22528),6144,34816,30608],#[(-30608),(-34816),0,22528,20964,(-6144),(-34816),(-27480)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[1247912,1047096,1018424,989752,991316,1019988,1047096,1042888],#[794819,790612,817720,846392,847956,819284,790612,794819]],(-14),1837707,2^60⟩),(⟨EasternCensus.owner82,false,#[#[1076624,1059384,1028664,999508,997944,1028664,1059384,1238751],#[694356,725076,755796,786516,784952,755796,725076,707835]],(-14),1784459,2^60⟩,⟨EasternCensus.owner82,true,#[#[176240,0,(-30720),(-61440),(-59876),(-30720),0,20368],#[(-20368),0,30720,59876,61440,30720,0,(-20368)]],(-14),0,2^60⟩)))
def axisTuples5:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[(-370399),(-386783),(-413221),(-406630),(-423014),(-472166),(-455782),(-526159)],#[53993,37609,0,(-16384),(-65536),(-58945),(-75329),(-101767)]],(-14),(-472166),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,28560,44944,61328,132226,86426,102810,119194],#[(-32768),(-16384),0,8713,25097,41481,70042,86426]],(-14),86425,2^60⟩)
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254436,156821,1221176,190334,533762,1288192,609987,164864,3118080,155648,2227200,1221176,951557,1221176,1221176,1221176,3325952,911844,1221176,1221176,4887552,1221176,601144,1221176,1375866,1221176,6974464,1221176,1221179,465380,1221176,2124800,6773760,32768,413156,447972,4849664,32768,5152768,32768,1221176,1432418,1221176,32768,7275520,190334,1221176,1221176,1221176,32768,1543380,531437,4963328,1221175,1221176,32768,8881152,32768,1221176,1221176,1341723],#[0,2844896,1944520,0,1541772,1939083,2885892,0,0,0,0,602112,603676,892444,1546650,0,1920391,895693,360448,131072,131072,360448,892444,1969803,1541772,603676,131072,0,0,131072,603676,1541772,1544900,602112,131072,0,0,131072,602112,1549256,1924860,892444,360448,131072,131072,360448,892444,0,0,1544118,892444,602112,603676,892444,1555288,2990452,0,2848024,0,1544900,1544900,1942212,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank20,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank24,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank28,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank30,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1 axisTuples5.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,9,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835772647542
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(5,⟨1,1,782⟩,⟨1,1,0⟩),(7,⟨1,1,3128⟩,⟨1,1,1564⟩),(8,⟨1,1,9532⟩,⟨1,1,6888⟩),(9,⟨1,1,12288⟩,⟨1,1,9402⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m140,m140,m140,m140,m140,m140,m140,m140,m122,m140,m140,m2,m140,m117,m140,m140,m140,m140,m140,m53,m140,m140,m140,m4,m140,m140,m140,m140,m140,m5,m140,m140,m140,m140,m16,m7,m140,m140,m140,m89,m140,m87,m140,m140,m140,m140,m140,m10,m140,m140,m140,m140,m140,m140,m140,m9,m140,m140,m140,m12,m140,m140,m140,m140]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 782 #[0,(-2737),(-5474),(-8211),(-10948),(-13685),(-16422),(-19159)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-7452),(-17522),(-23666),(-33736),(-39880),(-46024),(-56094),(-63546),(-70999),(-77143),(-84596),(-92049),(-99501),(-106954)]) (.tiny #[773185,768130,761986,751746,745603,740547,730307,720067,715013,708869,698629,692485,687430,677190,720067]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3128 #[0,(-10948),(-21896),(-32844),(-43792),(-54740)]) (.straight 1 1564 #[0,(-5474),(-10948),(-16422),(-21896),(-27370)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9532 #[0,(-33362),(-66724),(-100086),(-133448)]) (.straight 1 6888 #[0,(-24108),(-48216),(-72324),(-96432)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 9402 #[0,(-32907),(-65814),(-98721),(-131628),(-164535)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[0,24576,32768,57344,65536,73728,98304,106496,131072,139264,147456,172032,180224,204800,212992]) (.tiny #[205545,180969,156393,148201,123625,99049,74473,66281,41705,32768,8937,(-15639),(-23831),(-48407),(-56599)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[1935519,1935519,1932270,1932270,1932270,1932270,1932270,1929021,1929021,1929021,1929021,1929021,1925772,1925772,1988403]) (.tiny #[3249,0,0,(-3249),(-3249),(-3249),(-3249),(-6498),(-6498),(-6498),(-6498),(-9747),(-9747),(-9747),(-9747)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.2.1 axisTuples2.2.2.2 (.straight 1 0 #[0,1037880,1037880,1037880]) (.straight 1 0 #[0,0,0,714947]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.1 axisTuples5.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartad8c364bf3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7e1d489e9e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,13,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-66),10240,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-3633),(-2595),(-1557),(-519),519,1557,2595,3633]),(-54),2595,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-46),(-438),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[67721,46257,43454,40651,27070,24267,2803,0],#[67721,64918,43454,40651,37848,24267,21464,0],#[0,(-2803),(-755),(-2803),(-8947),(-19187),(-33523),(-51955)]],(-6),88956,2^60⟩,⟨EasternCensus.owner34,true,#[#[151527,147208,142889,177412,126505,144893,101929,91689],#[(-25930),(-36170),(-40489),0,(-10546),(-61192),(-42804),(-91689)],#[20480,2048,0,(-6144),(-16384),(-30720),(-49152),(-44568)]],(-16),59615,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-20573),(-14695),(-8817),(-2939),2939,8817,14695,20573]),(-45),27987,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-15407),(-11005),(-6603),(-2201),2201,6603,11005,15407]),(-43),16943,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-29232),(-20880),(-12528),(-4176),4176,12528,20880,29232]),(-40),45856,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-36666),(-26190),(-15714),(-5238),5238,15714,26190,36666]),(-33),(-14178),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[4417,3155,1893,631,(-631),(-1893),(-3155),(-4417)]),(-39),(-1619),2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-4096),0,2527,(-1569),2527,(-1569),(-1649),(-5745)],#[80,0,(-4096),0,(-4096),(-1569),2527,(-895)]],(-12),(-1569),2^60⟩,⟨EasternCensus.owner61,true,#[#[819519,817657,821753,825849,826036,830132,826036,819519],#[250095,254191,254378,258474,262570,260708,256612,272357]],(-10),1080227,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-35),2414,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-35),2414,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[0,(-8192),0,(-8192),(-16384),(-8192),(-16384),(-3697)],#[0,8192,0,50108,0,(-8192),0,(-8192)]],(-14),(-8192),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-11437),(-10426),(-2234),(-10426),(-12288),(-4096),0,(-6038)],#[3803,(-2234),1862,69969,8192,0,8192,58519]],(-14),(-2235),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-24576),0,8192,32768,40960,49152,73728,81920],#[24576,49152,57344,81920,90112,98304,122880,131072],#[(-106496),(-6762),(-73728),(-49152),(-40960),(-32768),(-8192),0]],(-28),106496,2^60⟩,⟨EasternCensus.owner68,true,#[#[73329,48753,40561,24576,0,(-40960),(-65536),(-73728)],#[212194,204002,188017,163441,184630,97905,81920,73728],#[130274,122082,106097,91991,56945,15985,0,(-8192)]],(-14),260947,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-6144),(-5705),(-5998),(-5559),(-5120),(-5120),(-4974),(-4535)],#[293,0,439,878,1024,1024,1463,1902],#[20254,0,439,878,24696,1024,1463,25866]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[7607,7899,8046,8485,8631,8631,9362,9509],#[51599,(-8046),(-7899),(-3511),0,(-7022),(-6583),(-6437)],#[(-146),(-146),0,731,1210,878,1317,1902]],(-21),5558,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-61440),(-24576),0,12288,28881,0,(-24576),(-61440)],#[(-61440),(-24576),0,12288,137718,0,(-24576),(-61440)]],(-7),(-47616),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-122880),(-73728),(-36864),(-12288),0,0,(-12288),(-12288)],#[(-75492),(-73019),0,(-36155),(-36155),(-36155),(-48443),709]],(-21),(-46907),2^60⟩),(⟨EasternCensus.owner72,false,#[#[12654,13239,13239,13239,13239,13824,13824,13824],#[(-17847),(-17847),(-17847),0,0,(-17262),(-17262),7580],#[(-585),1942,(-585),(-585),0,0,0,3963]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-3730),(-3730),(-3730),(-4315),(-1682),(-1682),(-1682),(-2560)],#[17661,0,(-293),17262,2341,1463,1463,21757],#[(-4389),(-399),(-1755),(-1755),(-2341),0,851,(-293)]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[2075,(-19300),(-19300),0,(-745),(-25321),(-17461),(-36509)],#[(-173528),(-154973),(-154973),(-154973),(-79855),(-200923),(-130371),(-253506)]],(-7),(-171201),2^60⟩,⟨EasternCensus.owner74,true,#[#[476353,476353,451777,476353,476353,468148,443572,447588],#[8205,0,24576,24576,0,26757,(-24576),(-11720)]],(-9),479425,2^60⟩),(⟨EasternCensus.owner75,false,#[#[0,(-19257),(-9017),(-19257),(-14416),(-4176),(-6676),3564],#[(-22821),(-12581),(-15081),(-4841),0,(-10240),0,(-10240)]],(-14),(-19257),2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,0,2793,(-7447),(-7261),27395,8671,10240],#[0,1569,7261,24869,17687,7447,10240,0]],(-14),10240,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[1516,27555,1516,3857,3857,1516,24044,1516],#[57105,(-24044),0,(-3857),(-3857),(-1516),(-24044),62238]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-1122331),(-1099803),(-1122331),(-1119751),(-1119751),(-1122091),(-1099563),(-1077035)],#[1077035,1099563,1122091,1119751,1119751,1124432,1099803,1182760]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[1017111,996631,975699,955219,957267,973172,992908,1015462],#[0,20480,40215,56121,58169,37689,17209,(-3724)]],(-14),1013387,2^60⟩,⟨EasternCensus.owner77,true,#[#[67531,20480,0,(-10852),9628,0,20480,69579],#[(-20480),0,20480,10852,31332,20480,0,(-20480)]],(-14),20480,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[8724,(-4841),7447,(-4841),0,12288,0,12288],#[399493,411781,399493,411781,416622,404334,416622,404334]],(-14),411781,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-4548),293,(-11995),(-11809),479,6171,0],#[(-11995),(-18166),(-12474),16969,0,(-12288),(-7447),(-9947)]],(-14),(-11995),2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-36864),(-18432),0,(-18432),(-36864),(-28317),(-46749),(-28317)],#[(-155381),(-136949),(-155381),(-40637),(-165266),(-183698),(-165266),(-146834)]],(-14),(-183698),2^60⟩,⟨EasternCensus.owner79,true,#[#[70946,73728,55296,0,15384,70680,89112,70680],#[(-197410),(-215842),(-160546),(-11982),0,(-145162),(-200458),(-197676)]],(-14),(-126730),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[230653,28672,0,(-22528),(-22528),0,28672,23299],#[(-23299),(-28672),0,22528,22528,0,(-28672),(-17687)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[43779,51200,22528,0,2048,30720,53248,47875],#[998679,993307,1015835,1044507,1046555,1024612,995355,1002775]],(-14),1046554,2^60⟩),(⟨EasternCensus.owner82,false,#[#[91575,60855,30135,0,0,30720,61440,243872],#[(-80643),(-61440),(-30720),0,0,(-30135),(-60855),(-91575)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1219358,1202203,1171483,1140763,1143396,1173531,1204251,1223454],#[(-82691),(-63488),(-32475),(-2633),0,(-30720),(-61440),(-78595)]],(-14),1140763,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[13375,0,(-16384),8768,(-81920),(-73143),(-45326),(-102902)],#[29759,13375,0,8777,13741,(-56759),(-73143),(-86518)]],(-14),(-73143),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-117543),(-98709),(-82325),(-98709),(-51603),(-35219),(-16384),0],#[0,18835,35219,82325,98709,82325,101159,117543]],(-14),0,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256586,157352,675840,198425,526737,1288192,1428070,165450,3118080,156234,2227200,824243,1037167,159159,1208054,195439,3325952,1428072,575875,(-972826),4887552,1428071,605651,868215,1392743,227914,6974464,1428069,1507133,468116,356938,2124800,6773760,32768,398922,450708,4849664,32768,5152768,32768,995797,1475041,1428069,32768,7275520,198425,1428071,451879,1428072,32768,1432488,532151,4963328,504290,1428069,32768,8881152,32768,375370,1428073,1428069],#[0,2842143,1931183,0,1540788,1938389,2833106,0,0,0,888540,599478,601526,0,1546503,0,1923470,890054,358986,131072,131072,359862,890294,1948156,1538740,599478,131072,0,0,131072,601526,1542835,1543873,599478,131072,0,0,131072,601526,1545919,1926583,889416,359863,131072,131072,360739,890879,0,0,1543314,890002,599478,603879,890879,1552383,2990383,0,2876490,0,1545921,1546400,1940955,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835772640374
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(5,⟨1,1,1038⟩,⟨1,1,292⟩),(7,⟨1,1,5878⟩,⟨1,1,4402⟩),(8,⟨1,1,8352⟩,⟨1,1,4096⟩),(9,⟨1,1,10476⟩,⟨1,1,(-1262)⟩),(11,⟨1,1,292⟩,⟨1,1,292⟩),(13,⟨1,1,292⟩,⟨1,1,292⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m141,m141,m141,m141,m141,m141,m141,m141,m120,m141,m141,m2,m141,m117,m141,m141,m141,m141,m141,m53,m141,m141,m141,m4,m141,m141,m141,m141,m141,m5,m141,m141,m141,m141,m16,m7,m141,m141,m141,m89,m141,m87,m141,m141,m141,m141,m141,m10,m141,m141,m141,m141,m141,m141,m141,m9,m141,m141,m141,m12,m141,m141,m141,m141]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1038 #[0,(-3633),(-7266),(-10899),(-14532),(-18165),(-21798),(-25431)]) (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088),(-5110),(-6132),(-7154)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[135442,113978,111175,89711,86908,84105,70524,67721,46257,43454,40651,27070,24267,2803,0]) (.tiny #[125597,115357,111038,106719,100575,90335,75999,59838,55519,51200,83701,34816,30497,10240,0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 5878 #[0,(-20573),(-41146),(-61719),(-82292),(-102865)]) (.straight 1 4402 #[0,(-15407),(-30814),(-46221),(-61628),(-77035)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8352 #[0,(-29232),(-58464),(-87696),(-116928)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 10476 #[0,(-36666),(-73332),(-109998),(-146664),(-183330)]) (.straight 1 (-1262) #[0,4417,8834,13251,17668,22085]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088),(-5110)]) (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088),(-5110)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088)]) (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[0,24576,32768,57344,65536,73728,98304,106496,131072,139264,147456,172032,180224,204800,212992]) (.tiny #[285523,260947,252755,236770,212194,171234,146658,130673,122481,97905,56945,32369,16384,8192,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-5851),(-6144),(-5705),(-5998),(-5559),(-5120),(-5120),(-4974),(-4535),(-4096),(-4096),(-3950),(-3511),(-3072),(-2633)]) (.tiny #[59206,(-439),(-292),0,147,585,585,732,1462,1609,1609,2048,2194,2925,3072]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-5193),(-5193),(-5193),(-4608),(-4608),(-4608),(-4608),(-4023),(-4023),(-4023),(-4023),(-3438),(-3438),(-3438),21404]) (.tiny #[13931,(-3730),(-4023),(-4023),(-4315),(-4608),(-2267),(-2267),(-2852),(-2853),(-219),(-219),(-1097),(-1097),19197]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart7e1d489e9e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart01769794b0
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,22,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-8358),(-5970),(-3582),(-1194),1194,3582,5970,8358]),(-66),11600,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-7007),(-5005),(-3003),(-1001),1001,3003,5005,7007]),(-54),5005,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-3465),(-2475),(-1485),(-495),495,1485,2475,3465]),(-46),(-1485),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-8234),(-7983),(-10031),(-16175),(-15924),(-15674),0,251],#[7190,5142,(-1002),(-752),34553,(-251),0,42033],#[40709,40960,38912,138077,30720,24576,14336,0]],(-6),31723,2^60⟩,⟨EasternCensus.owner34,true,#[#[25317,23269,18432,28672,14336,0,(-14336),(-28672)],#[(-25317),(-27365),(-32203),(-3534),(-36299),(-50635),(-64971),(-79307)],#[6144,0,(-2048),(-8192),(-18432),(-32768),(-47104),(-45056)]],(-16),(-53990),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-21294),(-15210),(-9126),(-3042),3042,9126,15210,21294]),(-45),28914,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-16254),(-11610),(-6966),(-2322),2322,6966,11610,16254]),(-43),17790,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19985),(-14275),(-8565),(-2855),2855,8565,14275,19985]),(-28),(-1614),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-31),1536,2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[21903,15645,9387,3129,(-3129),(-9387),(-15645),(-21903)]),(-37),(-7851),2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-15256),(-13579),(-9483),(-4076),20,(-4076),0,(-4096)],#[(-2659348),(-2655273),(-2659369),(-2644924),(-2649866),(-2645770),(-2644093),(-2648189)]],(-12),(-2659349),2^60⟩,⟨EasternCensus.owner61,true,#[#[(-10206),(-1657),2439,(-1367),0,4096,0,(-7503)],#[(-4096),0,1367,(-2439),6110,10206,6110,(-6178)]],(-10),0,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5922),(-4230),(-2538),(-846),846,2538,4230,5922]),(-35),1714,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-2373),(-1695),(-1017),(-339),339,1017,1695,2373]),(-35),2221,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5922),(-4230),(-2538),(-846),846,2538,4230,5922]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-2373),(-1695),(-1017),(-339),339,1017,1695,2373]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-2389000),(-2401495),(-2393303),(-2401495),(-2399462),(-2391270),(-2386033),(-2377841)],#[(-125611),0,(-112182),(-103990),(-101957),(-110149),(-101957),(-110149)]],(-14),(-2503452),2^60⟩,⟨EasternCensus.owner67,true,#[#[0,8192,0,(-24576),0,14860,14172,18234],#[(-2919318),(-2915255),(-2909276),(-2809788),(-2802162),(-2884700),(-2909276),(-2849058)]],(-14),(-2901084),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-59240),(-34664),(-26472),0,24576,32768,57344,65536],#[(-24576),0,8192,34664,59240,67432,92008,100200],#[0,24576,32768,95008,105188,92008,116584,124776]],(-28),165736,2^60⟩,⟨EasternCensus.owner68,true,#[#[58294,40195,161521,5742,0,(-45253),(-63353),(-81452)],#[52553,36199,18099,0,(-24576),(-50995),(-69094),(-85448)],#[16354,0,(-18099),54156,(-60775),(-87194),(-105293),(-121647)]],(-14),(-20708),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-6517),(-6517),(-4147),0,929,929,1858,4229],#[0,0,4147,7345,7446,7446,8376,72851],#[9003,0,4147,6517,10553,7446,8376,34179]],(-21),12471,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4750),(-3393),(-2715),(-1357),(-736),(-1357),0,679],#[(-3393),(-3393),(-2036),(-1357),3287,0,0,1357],#[(-1989391),(-1999309),(-1997951),(-1997273),(-1994917),(-1995916),(-1995916),(-1977717)]],(-21),(-1996571),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-2934514),(-2834572),(-2873074),(-2860786),(-2860786),(-2873074),(-2897650),(-2934514)],#[(-3377265),(-3340401),(-3315825),(-3303537),(-3216270),(-3315825),(-3340401),(-3373718)]],(-7),(-6236515),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,49152,86016,110592,122880,122880,110592,141081],#[(-95861),(-104217),(-73728),80391,80814,(-36864),(-49152),0]],(-21),75264,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-9728),(-6007),(-4568),(-1439),0,1439,2452,3892],#[(-8460),(-7020),(-3300),(-2452),13626,0,1439,29050],#[(-6007),(-4568),(-1439),0,6084,6084,5160,15562]],(-21),40,2^60⟩,⟨EasternCensus.owner72,true,#[#[11080,11506,11506,10254,14047,14473,14473,13222],#[0,(-17830),(-16898),(-13611),629,(-14862),(-14437),9626],#[(-4219),5286,0,0,(-1251),2036,2967,5408]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-22584),0,5303,29879,29879,5303,(-4944),(-41545)],#[(-38097),108057,0,100382,98334,(-10210),74860,(-55505)]],(-7),(-5146),2^60⟩,⟨EasternCensus.owner74,true,#[#[24576,0,49096,73672,73672,65949,41373,1691],#[(-160147),(-167870),(-118774),(-3971),0,(-118774),(-143350),(-137172)]],(-9),(-91126),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-13451),(-21334),(-11094),(-21334),(-16943),(-6703),0,(-118)],#[(-21217),(-21334),(-14632),(-4392),0,(-10240),0,4900]],(-14),(-21335),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-2111919),(-2122159),(-2111919),(-2122159),(-2120481),(-2110241),(-2117283),(-2107043)],#[(-4876),5364,(-1677),12502,10240,0,10240,0]],(-14),(-2111919),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[51371,28843,0,5039,5039,3261,25789,320021],#[40776,(-28617),(-6089),(-7867),(-6428),0,(-25356),(-54199)]],(-14),(-2828),2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,12,2399,0,22528,0],#[49636,(-24564),(-2036),(-4435),(-2048),0,(-24564),0]],(-14),(-2036),2^60⟩),(⟨EasternCensus.owner77,false,#[#[(-1953800),(-1974280),(-1984747),(-2005227),(-2003194),(-1996313),(-1975833),(-1955353)],#[(-49874),(-29394),(-8914),(-2033),0,(-20480),(-30947),(-51427)]],(-14),(-2005227),2^60⟩,⟨EasternCensus.owner77,true,#[#[11725,(-8755),226,11345,0,(-705),19775,57166],#[(-40255),(-19775),705,0,(-11345),(-226),8755,(-11725)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[4686,(-6765),5523,0,2344,14632,16088,18019],#[0,1930,3387,15675,18019,12495,24783,26117]],(-14),18018,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-5246),(-12288),0,(-12288),(-10611),1677,(-10611),1677],#[0,12288,0,12288,13965,1677,13965,6924]],(-14),1677,2^60⟩),(⟨EasternCensus.owner79,false,#[#[0,18432,0,36473,42557,48640,43906,62338],#[(-62338),(-43906),(-48640),(-42557),(-18432),0,(-18432),0]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-58212),(-39780),(-58212),(-113508),(-58212),(-18432),0,(-4774)],#[(-35007),(-39780),0,55296,73728,55296,0,23780]],(-14),(-39781),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-1728438),(-1713114),(-1741786),(-1770458),(-1769019),(-1736268),(-1707596),(-1495664)],#[(-49514),(-20842),20573,40582,42021,13349,(-15323),0]],(-14),(-1728438),2^60⟩,⟨EasternCensus.owner81,true,#[#[16526,25705,(-2967),(-34518),(-29873),0,28672,28201],#[(-1997856),(-1998327),(-1968454),(-1939782),(-1935138),(-1957666),(-1995360),(-1986182)]],(-14),(-1969656),2^60⟩),(⟨EasternCensus.owner82,false,#[#[66883,59888,29168,0,1439,32429,63149,252761],#[(-92059),(-63149),(-29640),(-1439),0,(-29168),(-59888),(-66883)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-11674),(-27072),(-56860),(-87580),(-85193),(-54825),(-24105),0],#[(-27072),(-2967),27753,58122,60509,29789,0,(-15398)]],(-14),(-27072),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-2833212),(-2849596),(-2875406),(-2856022),(-2940942),(-2957326),(-2973710),(-2999520)],#[0,31405,(-42194),(-58578),(-74962),(-124114),(-140498),(-166309)]],(-14),(-2999521),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-98304),(-81920),(-65536),(-16384),0,(-16384),0,16384],#[(-81920),(-65536),(-49152),(-65536),(-16384),0,16384,32768]],(-14),(-65536),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,258639,158528,499307,197779,533518,1288192,599436,167743,3118080,158527,2227200,(-1543908),1008656,155220,(-1543909),197599,3325952,1011726,(-1543908),150447,4887552,(-1543907),609699,823133,1386766,(-1543909),6974464,200396,(-1543908),466203,364967,2124800,6773760,32768,395308,448795,4849664,32768,5152768,32768,997007,(-1543905),301533,32768,7275520,197779,(-1543905),(-1543909),1049597,32768,(-1543907),533680,4963328,511546,(-1543909),32768,8881152,32768,436054,1457009,1294064],#[0,2828437,1916650,0,1529196,1927525,2844888,0,0,0,886374,597256,599643,888410,1534855,0,1913193,889163,354014,131072,131072,356050,0,1946568,1532236,597876,131072,0,0,131072,600843,1543911,1538319,599315,131072,0,0,131072,602282,1547947,1921233,892464,359090,131072,131693,362057,895855,0,0,1551838,894834,600517,605161,896869,1560328,2998912,0,2857918,0,1552016,1554373,1951150,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835768454262
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2388⟩),(5,⟨1,1,2002⟩,⟨1,1,990⟩),(7,⟨1,1,6084⟩,⟨1,1,4644⟩),(8,⟨1,1,12288⟩,⟨1,1,5710⟩),(9,⟨1,1,0⟩,⟨1,1,(-6258)⟩),(11,⟨1,1,1692⟩,⟨1,1,678⟩),(13,⟨1,1,1692⟩,⟨1,1,678⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m142,m142,m142,m142,m142,m142,m142,m142,m69,m142,m142,m2,m142,m117,m142,m142,m142,m142,m142,m53,m142,m142,m142,m4,m142,m142,m142,m142,m142,m5,m142,m142,m142,m142,m16,m7,m142,m142,m142,m89,m142,m87,m142,m142,m142,m142,m142,m10,m142,m142,m142,m142,m142,m142,m142,m9,m142,m142,m142,m12,m142,m142,m142,m142]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2388 #[0,(-8358),(-16716),(-25074),(-33432),(-41790),(-50148),(-58506),(-66864)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2002 #[0,(-7007),(-14014),(-21021),(-28028),(-35035),(-42042),(-49049)]) (.straight 1 990 #[0,(-3465),(-6930),(-10395),(-13860),(-17325),(-20790),(-24255)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-1044),(-3092),(-9236),(-8986),(-11033),(-17177),(-16927),(-16676),(-16426),(-16175),(-15925),(-15674),0,251,42284]) (.tiny #[0,(-2048),(-6886),(-8934),(-13771),(-25318),(-39654),(-53990),(-56038),(-60875),(-50635),(-64971),(-79307),(-93643),(-107979)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 6084 #[0,(-21294),(-42588),(-63882),(-85176),(-106470)]) (.straight 1 4644 #[0,(-16254),(-32508),(-48762),(-65016),(-81270)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 5710 #[0,(-19985),(-39970),(-59955),(-79940)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0]) (.straight 1 (-6258) #[0,21903,43806,65709,87612,109515]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1692 #[0,(-5922),(-11844),(-17766),(-23688),(-29610)]) (.straight 1 678 #[0,(-2373),(-4746),(-7119),(-9492),(-11865)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1692 #[0,(-5922),(-11844),(-17766),(-23688)]) (.straight 1 678 #[0,(-2373),(-4746),(-7119),(-9492)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-83816),(-59240),(-51048),(-26472),(-18280),8192,32768,40960,65536,73728,100200,124776,132968,157544,165736]) (.tiny #[110847,92748,76393,58294,33718,7299,(-10800),(-28899),(-45254),(-69829),(-96248),(-114348),(-132447),(-150546),(-166900)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-6517),(-6517),(-6517),(-4147),0,929,929,1858,4229,8375,8375,9304,10234,12605,77080]) (.tiny #[(-8143),(-8143),(-6786),(-6108),(-4751),(-4750),(-4750),(-3393),(-2715),(-1358),(-1357),(-1357),0,679,2036]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-18188),(-16748),(-13028),(-12180),(-8460),(-9728),(-8289),(-4568),(-3129),0,1439,2452,3891,5331,32942]) (.tiny #[11080,(-6750),(-6324),(-6324),(-7576),(-6644),(-3357),(-3357),(-4608),(-4183),(-390),(-389),(-1640),(-1215),22848]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart01769794b0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[5817,4155,2493,831,(-831),(-2493),(-4155),(-5817)]),(-58),(-1662),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-5817),(-4155),(-2493),(-831),831,2493,4155,5817]),(-66),8310,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-7966),(-5690),(-3414),(-1138),1138,3414,5690,7966]),(-54),5690,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-46),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[18432,12288,10240,4096,(-2048),(-8192),(-14336),(-16384)],#[0,(-6144),(-12288),(-14336),(-20480),(-26624),(-32768),(-38912)],#[0,(-2048),(-8192),75703,105041,(-26624),(-36864),(-51200)]],(-6),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[47722,45674,39530,73208,18741,8346,41578,0],#[0,(-10394),(-20789),(-22991),(-28981),(-39375),(-49770),(-60318)],#[28981,18432,16384,10240,0,(-10549),(-20943),(-23146)]],(-16),5835,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-26425),(-18875),(-11325),(-3775),3775,11325,18875,26425]),(-45),35511,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-13209),(-9435),(-5661),(-1887),1887,5661,9435,13209]),(-43),14745,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33194),(-23710),(-14226),(-4742),4742,14226,23710,33194]),(-40),51516,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-18375),(-13125),(-7875),(-2625),2625,7875,13125,18375]),(-28),(-1154),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[15869,11335,6801,2267,(-2267),(-6801),(-11335),(-15869)]),(-35),15138,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-6657),(-4755),(-2853),(-951),951,2853,4755,6657]),(-49),7242,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[8192,0,(-20143),(-28335),(-24239),(-16047),(-15453),(-7261)],#[(-74545),(-4437),(-65759),0,8631,(-61663),(-69855),(-89998)]],(-14),(-81806),2^60⟩,⟨EasternCensus.owner67,true,#[#[19769,4531,12723,4531,(-8192),0,8192,25604],#[(-1094526),(-1086334),(-1078142),(-975120),(-1078142),(-1090865),(-1082673),(-1090865)]],(-14),(-1078142),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-647166),(-632173),(-617181),(-608989),(-561680),(-585804),(-564011),(-555819)],#[647166,668959,677151,718132,733065,715329,737122,738513],#[(-1155894),(-1116027),(-1125909),(-1084928),(-1102724),(-1087731),(-1072739),(-1064547)]],(-28),(-973200),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-32768),(-48512),71808,(-81280),(-88192),(-121600),(-129792),(-145536)],#[32768,8192,0,(-15744),(-40320),(-73728),(-73088),(-88832)],#[130432,105856,97664,89472,64896,23936,15744,0]],(-14),(-16384),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[(-65223),(-65223),(-65223),(-65223),(-60217),(-65223),(-65223),1223],#[(-135879),(-152263),(-152263),(-152263),(-144713),(-152263),(-152263),(-152263)]],(-21),(-213390),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,0,0,0,57344],#[16384,0,0,25486,0,0,0,15206]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-1002078),(-977502),(-952926),(-940638),(-940638),(-952926),(-977502),(-1014366)],#[(-1513931),(-1489355),(-1464779),(-1452491),(-1452491),(-1464779),(-1489355),(-1517552)]],(-7),(-2453033),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-73728),(-36864),(-12288),0,12288,12288,0,36864],#[(-110592),(-73728),(-36864),(-12288),0,0,(-12288),0]],(-21),1536,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[(-212679),(-206308),(-212679),(-212679),(-206308),(-212679),(-212679),(-203577)]],(-21),(-208071),2^60⟩,⟨EasternCensus.owner72,true,#[#[112839,112839,112839,112839,112839,112839,112839,112839],#[(-117447),(-117447),(-117447),(-117447),(-117447),(-117447),(-117447),(-84679)],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-656492),(-631916),(-631916),(-607340),(-607340),(-631916),(-681068),(-696899)],#[(-1301092),(-1186786),(-1276516),(-1165127),(-1161771),(-1276516),(-1199431),(-1332072)]],(-7),(-1905360),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-49152),(-49152),(-24576),0,0,(-24576),(-49152),(-76755)],#[(-24576),(-49152),(-24576),122380,0,0,(-24576),(-64313)]],(-9),(-46080),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-277687),(-289105),(-278865),(-289105),(-281555),(-271315),(-277447),(-280377)],#[(-1178),(-4108),(-10240),0,7550,(-2690),7550,(-2690)]],(-14),(-281555),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-374),0,10240,0,(-11792),20736,(-11792),(-1552)],#[(-704549),(-694309),(-704549),(-694309),(-704549),(-716341),(-706101),(-705727)]],(-14),(-706101),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-22528),0,(-22528),(-19342),(-19342),(-22528),0,22528],#[(-22528),0,22528,19342,19342,22528,0,84878]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[221269,198741,170069,173255,173255,170069,192597,170069],#[23979,(-52935),(-30407),(-33593),(-32455),(-30407),(-52935),(-81607)]],(-14),139662,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[31017,10537,6827,8647,(-11833),0,16392,49607],#[(-28225),(-7745),8647,41789,0,1820,(-1890),(-22370)]],(-14),8647,2^60⟩,⟨EasternCensus.owner77,true,#[#[39148,18668,0,(-1812),(-22292),(-1812),18668,39148],#[(-851346),(-830866),(-810386),(-789906),(-810386),(-812199),(-830866),(-851346)]],(-14),(-812199),2^60⟩),(⟨EasternCensus.owner78,false,#[#[10529,12288,2206,(-10082),0,12288,0,12288],#[(-1759),10529,(-1759),10529,20610,8322,(-1759),0]],(-14),10528,2^60⟩,⟨EasternCensus.owner78,true,#[#[18078,11321,19631,7343,0,12288,4612,16900],#[1178,13466,5790,34974,14336,(-1552),6758,0]],(-14),18078,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner79,false,#[#[(-22414),(-55296),(-73728),(-55296),(-73728),(-55296),0,18432],#[(-92160),(-36864),(-18432),0,(-18432),0,(-18432),(-36864)]],(-14),(-73728),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-460195),(-491756),(-493954),(-512386),(-514288),(-516624),(-498192),(-516624)],#[18432,0,18432,16095,173389,(-4238),(-6437),(-24869)]],(-14),(-498193),2^60⟩),(⟨EasternCensus.owner81,false,#[#[139577,150727,122055,100665,99527,122055,150727,358485],#[(-9102),(-11150),17522,40050,38912,17522,(-11150),0]],(-14),139577,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-2048),0,(-18432),(-51200),(-50062),(-28672),0,198656],#[0,(-2048),26624,48014,49152,26624,(-2048),0]],(-14),(-2048),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[111694,127893,65536,49152,32768,16384,0,(-44283)],#[93435,77051,32768,16384,0,(-16384),(-32768),(-62542)]],(-14),49152,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-1865463),(-1825738),(-1809354),(-1796148),(-1779764),(-1763380),(-1746996),(-1730612)],#[(-118467),(-102083),(-85699),(-69315),(-52931),(-39725),0,16384]],(-14),(-1849079),2^60⟩))
def bank10:Tariff:=.two ⟨9,49,#[19,29,39,59],#[0,28672,16384,0,2731,54040,321861,0,0,0,4096,(-5461),96711,41415,6827,0,16384,4096,195698,(-8192),310386,195698,39140,(-8192),(-4096),92160,(-24576),521102,521102,308110,92160,(-4096),1178,88747,305835,0,518827,16384,88747,0,5274,32313,188871,303559,303559,188871,32313,0,0,1109,(-4096),84196,0,30037,(-4096),393899,0,(-2987),0,(-4096),(-4096),28237,0,0],#[0,(-4096),(-4096),0,19497,(-9301),(-17562),0,0,0,0,4096,0,(-9370),(-13466),0,(-20480),0,503272,679400,699880,0,203353,(-20480),(-16384),305152,664462,20480,16384,666275,305152,(-16384),30679,343528,703976,978408,998888,705788,343528,29501,(-15019),(-2731),503272,679400,0,505084,203353,0,0,12020,(-2731),0,324161,(-28672),(-40960),(-53248),0,35157,0,(-13666),6814,(-40960),0,0],2,4,(-4096)⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,(-45824),(-15104),0,(-9102),44146,742156,0,0,0,8192,(-22528),(-21390),13426,159061,0,(-15104),17522,(-21390),14336,(-52110),(-22528),13426,325071,(-6372),(-21390),9330,137216,(-113550),(-52110),(-21390),152690,0,(-22528),14336,137216,137216,14336,(-22528),0,290670,13426,(-22528),14336,14336,(-21390),13426,0,0,(-6372),8192,(-22528),(-21390),8192,167794,827847,0,(-37092),0,161792,(-30720),(-22528),0,0],#[0,(-8192),82903,0,0,75886,392858,0,0,0,(-8192),21390,22528,(-8192),6372,0,66983,(-4096),99214,(-9330),189326,99214,(-8192),(-30720),0,22528,189326,377742,377742,189326,22528,0,7550,21390,189326,377742,377742,(-9330),21390,6372,72444,(-8192),99214,189326,189326,99214,(-8192),0,0,12032,(-8192),21390,25165,(-8192),15104,(-15616),0,(-74866),0,9102,9102,15104,0,0],0,0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253704,159062,535032,200283,530545,394128,605982,164864,3118080,155648,2227200,837747,296135,151552,296135,296135,3325952,296138,296135,296135,4887552,453072,621743,296138,1408524,296135,6974464,200704,296135,465806,296135,2124800,6773760,32768,296135,448398,4849664,32768,5152768,32768,296135,296139,296135,32768,7275520,200283,296136,296135,1040039,32768,296141,533278,4963328,296135,446464,32768,8881152,32768,457615,296137,296136],#[0,2865362,1941578,0,1539186,1934560,2890508,0,0,0,892018,602112,603250,892018,1545558,0,1925656,896114,360448,131072,131072,360448,892018,1965519,1539186,603250,131072,0,0,131072,603250,1539186,1546736,602112,131072,0,0,131072,602112,1545558,1931118,892018,360448,131072,131072,360448,892018,0,0,1551218,892018,602113,605887,892018,1554290,2976199,0,2834103,0,1548289,1548288,1924686,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank10,bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank28,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,bank31,(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,9,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073705348095,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4250975835772648566
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1662)⟩,⟨1,1,1662⟩),(5,⟨1,1,2276⟩,⟨1,1,0⟩),(7,⟨1,1,7550⟩,⟨1,1,3774⟩),(8,⟨1,1,9484⟩,⟨1,1,5250⟩),(9,⟨1,1,(-4534)⟩,⟨1,1,1902⟩)]
theorem extraOK:∀i s:Cell,(i=8 → s≠10 ∧ s≠13 ∧ s≠22) → chart.extra i s=true:=by
 have blocked8:∀s:Cell,s≠10 ∧ s≠13 ∧ s≠22 → chart.extra 8 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠8 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h8
 by_cases eq8:i=8
 · subst i; exact blocked8 s (h8 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq8) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m143,m143,m143,m143,m143,m143,m143,m143,m144,m143,m143,m2,m143,m117,m143,m143,m143,m143,m143,m53,m143,m143,m143,m4,m143,m143,m143,m143,m143,m5,m143,m143,m143,m143,m16,m7,m143,m143,m143,m89,m143,m87,m143,m143,m143,m143,m143,m10,m143,m143,m143,m143,m143,m143,m143,m9,m143,m143,m143,m12,m143,m143,m143,m143]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1662) #[0,5817,11634,17451,23268,29085,34902,40719,46536]) (.straight 1 1662 #[0,(-5817),(-11634),(-17451),(-23268),(-29085),(-34902),(-40719),(-46536)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2276 #[0,(-7966),(-15932),(-23898),(-31864),(-39830),(-47796),(-55762)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[18432,12288,6144,0,(-2048),(-8192),(-14336),(-20480),(-26624),(-28672),(-34816),(-40960),(-47104),(-53248),(-55296)]) (.tiny #[47722,37328,26933,24731,18741,8346,(-2048),(-12596),(-14645),(-20789),(-31029),(-41577),(-51972),(-49770),(-60318)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 7550 #[0,(-26425),(-52850),(-79275),(-105700),(-132125)]) (.straight 1 3774 #[0,(-13209),(-26418),(-39627),(-52836),(-66045)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9484 #[0,(-33194),(-66388),(-99582),(-132776)]) (.straight 1 5250 #[0,(-18375),(-36750),(-55125),(-73500)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-4534) #[0,15869,31738,47607,63476,79345,95214]) (.straight 1 1902 #[0,(-6657),(-13314),(-19971),(-26628),(-33285),(-39942)]) rfl rfl rfl EasternCensus.covers50,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,14993,29985,38177,59970,61362,83155,91347,106340,121332,129524,151318,152709,174502,182694]) (.tiny #[0,(-24576),(-40320),(-48512),(-73088),(-106496),(-122240),(-121600),(-155008),(-161920),(-195328),(-203520),(-219264),(-218624),(-234368)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,(-65223),(-217486)]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,0,0,(-212679)]) (.straight 1 0 #[0,112839,(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
BoundBooks.ordinary 31 bank31,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart26db6c03f0
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,60,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7966),(-5690),(-3414),(-1138),1138,3414,5690,7966]),(-66),11152,2^60⟩),(⟨EasternCensus.owner34,false,#[#[121856,119808,113664,107520,101376,95232,89088,82944],#[(-673280),(-679424),(-685568),(-687616),(-670777),(-699904),(-706048),(-712192)],#[16384,10240,8192,94208,0,(-10240),(-20480),(-34816)]],(-6),(-553472),2^60⟩,⟨EasternCensus.owner34,true,#[#[20480,18432,12288,6144,0,(-6144),(-12288),(-14336)],#[14336,8192,6144,0,(-6144),(-12288),(-18432),(-24576)],#[(-1210937),(-1229369),(-1231417),(-1237561),(-1243705),(-1249849),(-1255993),(-1258041)]],(-16),(-1233465),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner61,false,#[#[(-10012),(-5916),(-1820),(-4096),0,35044,3868,(-228)],#[(-13881),35271,(-10012),7737,(-8192),(-4096),0,7418]],(-12),(-10013),2^60⟩,⟨EasternCensus.owner61,true,#[#[0,4096,5916,10012,10012,14108,10012,4096],#[0,4096,4096,24318,10012,14108,10012,34695]],(-10),14108,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[8192,0,(-6144),(-14336),(-9785),(-1593),16839,17977],#[(-863224),(-780060),(-843655),(-835463),(-830912),(-839104),(-845248),(-853440)]],(-14),(-845248),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-16384),(-8192),0,(-8192),3868,10012,18204,26396],#[(-16384),(-8192),0,95224,95224,10012,18204,32647]],(-14),10012,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-459093),(-309817),(-426401),(-351278),(-393709),(-385517),(-361017),(-350504)],#[241838,296012,274531,299031,307223,315415,339991,350504],#[(-24576),0,24576,49152,76231,51397,107270,84089]],(-28),(-26898),2^60⟩,⟨EasternCensus.owner68,true,#[#[71498,58254,181134,20434,0,(-13244),(-26487),(-51063)],#[173625,153190,135805,153752,102127,77551,64307,51063],#[0,(-24576),(-37820),(-46012),(-1638),(-96074),(-104266),(-126703)]],(-14),106177,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[58937,58937,58937,58937,58937,58937,58937,58937],#[(-9785),(-63033),(-63033),(-63033),(-63033),(-63033),(-63033),0],#[0,0,0,0,4551,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[53248,0,0,0,0,0,0,53248],#[7737,0,0,12288,12288,0,0,12288]],(-21),4096,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-13824),23040,47616,72192,59904,47616,23040,43095],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-51200)]],(-7),0,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110592),(-73728),(-36864),(-12288),53248,0,(-12288),0],#[0,36864,61440,73728,268136,86016,73728,110592]],(-21),75264,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,216633],#[0,0,0,18432,0,0,0,0],#[0,0,0,0,0,0,0,9785]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[208384,1536,1536,1536,1536,1536,1536,1536],#[0,0,0,0,0,0,0,10240],#[(-6144),(-6144),(-6144),(-6144),(-6144),(-6144),0,(-6144)]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-39928),(-15352),0,24576,24576,0,21967,(-122880)],#[9224,33800,49152,159744,73728,49152,0,19008]],(-7),36872,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-382976),(-392200),(-343048),(-318472),(-318472),(-332808),(-357384),(-382976)],#[(-1055744),(-1070080),(-1020928),(-905224),(-905224),(-1005576),(-1030152),(-1055744)]],(-9),(-1385480),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[25600,21049,62464,21049,25600,35840,46080,56320],#[(-20480),(-10240),0,10240,14791,4551,14791,11863]],(-14),35840,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),(-10695),(-20935),0,10240,0,4551],#[(-407780),(-403228),(-413468),(-392533),(-371826),(-392533),(-392988),(-403228)]],(-14),(-403229),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-309248),(-280576),(-309248),(-307200),(-307200),(-309248),(-286720),(-2503)],#[264192,286720,309248,307200,307200,309248,286720,309248]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[294912,26624,(-2048),0,0,(-2048),20480,0],#[0,(-20480),2048,0,0,2048,(-20480),51200]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[61440,20480,0,(-20480),0,(-3292),17188,71225],#[(-37668),(-17188),3292,0,20480,0,(-20480),(-40960)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[204800,184320,163840,143360,143360,163840,184320,209351],#[(-40960),(-20480),0,20480,20480,0,(-20480),(-40960)]],(-14),163840,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-29127),(-22983),(-33344),(-43463),(-36864),(-24576),(-12288),0],#[(-12288),0,12288,24576,31175,21056,10695,16839]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner78,true,#[#[7737,(-6599),28217,(-19342),0,12288,0,12288],#[(-12288),0,(-12288),29127,31858,7054,6599,(-5689)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-22983),(-41415),(-59847),(-4551),0,18432,0,23696],#[(-78279),(-59847),(-78279),(-59847),(-18432),0,(-18432),(-36864)]],(-14),(-59847),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-38791),(-20359),(-38791),(-36894),0,(-18432),0,(-18432)],#[(-20359),(-38791),(-20359),186368,(-1896),53248,(-18432),0]],(-14),(-38791),2^60⟩),(⟨EasternCensus.owner81,false,#[#[194560,0,(-28672),(-57344),(-57344),(-28672),0,204345],#[(-2048),0,34816,57344,57344,28672,0,0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[59392,57344,32768,0,0,28672,57344,251904],#[(-59392),(-57344),(-22528),0,0,(-22528),(-57344),(-59392)]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[61440,30720,0,(-30720),(-30720),0,30720,210489],#[(-57344),(-30720),0,30720,30720,0,(-30720),(-61440)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[169984,0,(-30720),(-61440),(-61440),(-30720),0,169984],#[(-26624),0,30720,61440,61440,30720,0,(-26624)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[131072,114688,65536,49152,32768,16384,0,(-31266)],#[(-743750),(-715306),(-791400),(-807784),(-824168),(-840552),(-856936),(-906088)]],(-14),(-775016),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,16384,32768,81920,98304,81920,118587,134971],#[0,36667,53051,36667,85819,102203,118587,134971]],(-14),134971,2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256570,155648,616448,183296,536918,397312,616448,164864,3118080,155648,2227200,858909,620315,214585,616448,184832,3325952,616448,616448,(-163840),4887552,616448,587321,798265,1378762,196608,6974464,192512,1911028,466944,299463,2124800,6773760,32768,414720,449536,4849664,32768,5152768,32768,616449,616450,616448,32768,7275520,183296,1129920,449536,1053924,32768,625779,539648,4963328,507904,409600,32768,8881152,32768,466944,619422,616450],#[0,2831366,1911011,1533952,1533952,1921024,2868322,0,0,0,890880,602112,602112,890880,1540096,0,1910784,890880,360448,131072,131072,360448,890880,1957888,1533952,602112,131072,0,0,131072,602112,1533953,1533952,602112,131072,0,0,131072,602112,1538504,1913408,890880,360448,131072,131072,360448,890880,0,0,1544192,890880,602112,602112,890880,1556935,2975060,0,2841150,0,1543737,0,1939031,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 3098054331165801598
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2276⟩),(8,⟨1,1,12288⟩,⟨1,1,4096⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m145,m145,m145,m145,m145,m145,m145,m145,m145,m145,m145,m2,m145,m117,m145,m145,m145,m145,m145,m53,m145,m145,m145,m4,m145,m145,m145,m145,m145,m5,m145,m145,m145,m145,m116,m7,m145,m145,m145,m89,m145,m87,m145,m145,m145,m145,m145,m10,m145,m145,m145,m145,m145,m145,m145,m9,m145,m145,m145,m12,m145,m145,m145,m145]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 2276 #[0,(-7966),(-15932),(-23898),(-31864),(-39830),(-47796),(-55762),(-63728)]) rfl rfl rfl EasternCensus.covers17,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-551424),(-557568),(-563712),(-565760),(-571904),(-578048),(-584192),(-590336),(-596480),(-602624),(-604672),(-610816),(-616960),(-623104),(-629248)]) (.tiny #[34816,28672,26624,20480,14336,8192,2048,(-4096),(-6144),(-12288),(-18432),(-24576),(-30720),(-36864),(-38912)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-217255),(-163081),(-184563),(-160062),(-151871),(-143679),(-119179),(-110986),(-86486),(-78294),(-70102),(-45602),(-35089),(-10513),0]) (.tiny #[245123,224688,207303,194059,173624,149049,135805,122561,97985,77551,64307,51063,26488,13244,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,58937,(-4096),(-4096)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,1536,1536,(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart26db6c03f0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[5285,3775,2265,755,(-755),(-2265),(-3775),(-5285)]),(-58),(-1510),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-66),10240,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-3773),(-2695),(-1617),(-539),539,1617,2695,3773]),(-54),2695,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[3395,2425,1455,485,(-485),(-1455),(-2425),(-3395)]),(-44),2425,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[16384,10240,8192,2048,0,(-5677),(-7725),(-13402)],#[18432,16384,10240,8192,2048,0,(-5677),(-7725)],#[2048,0,(-6144),(-8192),97226,(-20480),(-30720),(-45056)]],(-6),22528,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-6144),(-16384),(-22528),(-20480),9737,(-45056),(-55296),(-63488)],#[6144,0,(-6144),30612,(-22528),(-32768),(-40960),(-49152)],#[49152,43008,40960,34816,24576,14336,0,(-6144)]],(-16),(-20480),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-3773),(-2695),(-1617),(-539),539,1617,2695,3773]),(-45),6387,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-41),1536,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-31563),(-22545),(-13527),(-4509),4509,13527,22545,31563]),(-40),49186,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-24647),(-17605),(-10563),(-3521),3521,10563,17605,24647]),(-28),(-2946),2^60⟩),(⟨EasternCensus.owner67,false,#[#[844477,836285,821949,813757,817853,826045,821302,829494],#[(-37187),(-28995),(-33738),(-4096),0,(-29642),(-11192),(-52170)]],(-14),792307,2^60⟩,⟨EasternCensus.owner67,true,#[#[0,12935,0,(-8192),(-16384),8192,16384,23175],#[(-35355),(-28564),0,68446,(-3988),(-12180),(-20372),36002]],(-14),(-12180),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[0,123410,3674,93409,49125,57991,82414,90606],#[0,54038,33289,57712,78740,90328,112029,120221],#[(-54317),(-29894),(-21028),0,24423,33136,57712,65904]],(-28),156510,2^60⟩,⟨EasternCensus.owner68,true,#[#[77680,63416,179182,24576,0,(-24576),22708,(-39002)],#[77680,53104,38840,24576,0,(-34888),(-49152),(-49314)],#[112568,87992,73728,65536,40960,0,(-14264),(-14426)]],(-14),110448,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-1370597),(-1370597),(-1370597),(-1370597),(-1370597),(-1370597),(-1370597),(-1370597)],#[1432540,1370597,1370597,1370597,1370597,1370597,1370597,1432971],#[20983,0,0,0,1078,0,0,21414]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[2879955,2879955,2879955,2879955,2879955,2879955,2879955,2879955],#[0,(-61943),(-61943),(-61943),(-61943),(-61943),(-61943),0],#[20983,0,0,0,0,0,0,20983]],(-21),2822108,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-12288),0,24576,36864,36864,24576,0,6431],#[(-12288),12288,24576,36864,36864,24576,0,(-36864)]],(-7),26112,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-86016),(-49152),(-24576),(-12288),48721,0,3988,28564],#[(-114580),(-77716),(-53140),(-28564),166211,(-12288),(-12288),0]],(-21),(-10752),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,0,5174,0,0,25510],#[0,3593,0,0,1078,0,0,431]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[1486318,1486318,1486318,1486318,1486318,1486318,1486318,1486318],#[33271,0,0,12288,12288,0,0,37367],#[(-3593),0,(-3593),(-3593),(-3593),(-3593),(-3593),(-3593)]],(-21),1487333,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-35247),(-10671),(-10671),13905,13905,(-10671),0,(-50230)],#[54541,184643,79117,189709,103693,79117,29965,27486]],(-7),71518,2^60⟩,⟨EasternCensus.owner74,true,#[#[691631,694865,719441,744017,744017,737981,713405,691631],#[(-21773),(-27810),(-3234),116628,136569,24576,0,(-21773)]],(-9),719279,2^60⟩),(⟨EasternCensus.owner75,false,#[#[1094171,1104411,1095141,1084901,1090075,1100315,1090075,1095572],#[671151,676648,666408,676648,683331,671582,662312,672552]],(-14),1766723,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-5174),5066,(-5174),(-6144),4096,(-6144),4096],#[(-9270),970,(-9270),3988,0,(-10240),0,(-5174)]],(-14),(-5174),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,22528,1078,8192,8192,1078,30828,313308],#[71105,(-15414),7114,0,0,7114,(-14336),71536]],(-14),8192,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-1358884),(-1336356),(-1357806),(-1350692),(-1350692),(-1357806),(-1335278),(-1357806)],#[1421797,1335278,1357806,1350692,1350692,1357806,1336356,1421797]],(-14),0,2^60⟩),(⟨EasternCensus.owner78,false,#[#[14013,0,12288,0,5174,17462,5174,15414],#[(-3126),7114,(-5174),7114,12288,0,12288,0]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[1059301,1049384,1061672,1049384,1043348,1055636,1051109,1063397],#[(-20049),(-7761),(-12288),0,5821,(-18324),(-6036),(-13905)]],(-14),1043348,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[849974,868406,849974,831542,877460,878538,864957,883389],#[(-33415),(-14983),(-28564),118676,18432,0,(-18432),0]],(-14),849974,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-17785),0,(-18432),(-23390),(-68985),(-13689),4743,(-13689)],#[(-123419),(-201135),(-145839),0,(-145839),(-177960),(-196392),(-178607)]],(-14),(-196392),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-431),(-209830),(-237424),(-254886),(-254886),(-237424),(-208752),0],#[12791,0,28672,46134,46134,28672,1078,13222]],(-14),(-208752),2^60⟩,⟨EasternCensus.owner81,true,#[#[225783,16384,0,(-28672),(-28672),(-11210),17462,4671],#[(-4671),(-17462),11210,28672,28672,0,(-16384),(-4671)]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[184823,0,(-30720),(-60362),(-60362),(-29642),1078,12863],#[(-12863),(-1078),29642,60362,60362,30720,0,(-12432)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-1156635),(-1169498),(-1199140),(-1229860),(-1229860),(-1199140),(-1168420),(-1156635)],#[1156635,1168420,1199140,1229860,1229860,1199140,1169498,1156635]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[234065,217681,168529,152145,135761,119377,102993,53841],#[307820,291436,242284,225900,209516,193132,176748,127596]],(-14),361661,2^60⟩,⟨EasternCensus.owner83,true,#[#[0,37942,54326,118784,142138,96687,134629,151013],#[(-54326),(-16384),0,58386,81740,42361,80303,96687]],(-14),96687,2^60⟩))
def bank9:Tariff:=.parity
def bank10:Tariff:=.two ⟨9,49,#[19,29,39,59],#[0,283702,(-4743),(-647),0,15737,11641,0,0,0,7545,83788,15737,19833,15737,0,(-21127),(-647),184140,299798,300769,187051,11641,(-647),(-6791),79692,7545,511713,15737,300661,12288,0,(-6791),5497,296673,510635,511605,299583,84543,4096,5497,28385,181877,296565,297535,183817,12288,0,0,(-2695),(-4743),79477,80447,4096,0,361544,0,(-6791),0,(-6791),(-6791),(-10887),0,0],#[0,2048,2048,4096,0,(-2048),(-14336),0,0,0,207207,0,(-2048),207207,2048,0,(-21127),207710,(-16384),(-10240),756071,6144,2048,28097,(-17031),(-16384),(-20480),1111345,12288,16384,12288,37259,19402,(-20480),(-16384),1089788,16384,755101,355741,4096,(-20480),207207,(-4096),0,755532,536935,12288,0,0,(-4096),0,330950,354124,202465,32337,(-12288),0,(-8192),0,0,36612,(-16384),0,0],2,4,(-647)⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,(-100675),(-80195),(-64710),0,21306,349956,0,0,0,(-100675),(-80195),(-77608),(-122880),(-109514),0,(-2731),(-103155),(-80195),0,0,(-61440),(-93130),(-72650),(-70854),(-82675),0,0,252012,0,(-102400),(-64063),(-70854),(-83752),68770,249964,0,71680,(-81920),(-59967),(-91334),(-111814),(-82890),(-40960),69632,(-40960),(-96364),0,0,(-121802),(-101322),(-82890),(-81920),(-98412),(-77932),395785,0,(-101322),0,(-70854),(-70854),(-77932),0,0],#[0,(-13402),7078,32516,0,9988,30468,0,0,0,27558,366808,369826,30468,50948,0,5030,25510,565464,756898,(-8444),545846,40960,20480,47499,379096,765090,(-70854),1029174,731136,356352,0,11066,382114,759916,(-50374),1024000,(-8659),11821,37259,1796,22276,550912,743424,(-11138),11821,32301,0,0,38660,52026,31546,9342,29822,11821,(-8659),0,55691,0,30468,(-6144),9342,0,0],0,0,(-70854)⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254655,157750,469515,184913,529604,391168,597675,164864,3118080,155648,2227200,1665007,1044331,1665006,1266078,1665006,3325952,1665007,1665006,(-1204206),4887552,328813,1665006,1665007,1411303,(-41894),6974464,(-1006628),1665011,460800,1665006,2124800,6773760,32768,408576,443392,4849664,32768,5152768,32768,1665009,1397582,1665006,32768,7275520,184913,1146935,443392,1012344,32768,1665007,527666,4963328,495616,438272,32768,8881152,32768,1665006,1665007,1665011],#[0,2867271,1948259,1548791,0,1944163,2894434,0,0,0,897024,602112,602112,897024,1563342,0,1927130,897525,360448,131072,131072,360448,897024,1985014,1548791,602112,131072,0,0,131072,603190,1548791,1549869,602112,131072,0,0,131072,603190,1553965,1927778,897024,361418,131072,131072,360448,897024,0,0,1555150,897024,603190,603190,897024,1559893,2945761,0,2847114,0,1550192,1549222,1936725,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank9,bank10,bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,bank25,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835772648558
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1510)⟩,⟨1,1,2048⟩),(5,⟨1,1,1078⟩,⟨1,1,(-970)⟩),(7,⟨1,1,1078⟩,⟨1,1,0⟩),(8,⟨1,1,9018⟩,⟨1,1,7042⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m146,m146,m146,m146,m146,m146,m146,m146,m146,m146,m146,m2,m146,m117,m146,m146,m146,m146,m146,m53,m146,m146,m146,m4,m146,m146,m146,m146,m146,m5,m146,m146,m146,m146,m14,m7,m146,m146,m146,m89,m146,m87,m146,m146,m146,m146,m146,m10,m146,m146,m146,m146,m146,m146,m146,m9,m146,m146,m146,m12,m146,m146,m146,m146]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1510) #[0,5285,10570,15855,21140,26425,31710,36995,42280]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1078 #[0,(-3773),(-7546),(-11319),(-15092),(-18865),(-22638),(-26411)]) (.straight 1 (-970) #[0,3395,6790,10185,13580,16975,20370,23765]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[34816,28672,26624,20480,18432,12288,10240,4096,2048,(-3629),(-5677),(-11354),(-13402),(-19079),(-21127)]) (.tiny #[0,(-10240),(-16384),(-22528),(-28672),(-38912),(-49152),(-57344),(-65536),(-71680),(-77824),(-88064),(-96256),(-104448),(-112640)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1078 #[0,(-3773),(-7546),(-11319),(-15092),(-18865)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9018 #[0,(-31563),(-63126),(-94689),(-126252)]) (.straight 1 7042 #[0,(-24647),(-49294),(-73941),(-98588)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[0,54038,3674,57712,36963,57991,82414,90606,115703,123895,148318,169346,178212,202635,210827]) (.tiny #[155360,130784,116520,102256,77680,42792,28528,14264,(-10312),(-34888),(-59464),(-73728),(-73890),(-88154),(-88316)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-1370597),0,0]) (.straight 1 0 #[0,2879955,2818012,2818012]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,1486318,1486318,1482725]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.ordinary 25 bank25,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart93e0ebf8be
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,14,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[11522,8230,4938,1646,(-1646),(-4938),(-8230),(-11522)]),(-58),(-4536),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-11522),(-8230),(-4938),(-1646),1646,4938,8230,11522]),(-66),15216,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1862),(-1330),(-798),(-266),266,798,1330,1862]),(-52),798,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[1862,1330,798,266,(-266),(-798),(-1330),(-1862)]),(-40),2394,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[4096,2048,0,(-2048),(-4096),(-6144),(-8192),(-10240)],#[12288,10240,8192,6144,4096,2048,0,(-2048)],#[24576,22528,24576,22528,16384,10240,0,(-14336)]],(-6),34816,2^60⟩,⟨EasternCensus.owner34,true,#[#[26210,22252,18294,12150,22828,3958,0,26210],#[(-259584),(-261632),(-267776),(-228908),(-238435),(-279926),(-286070),(-290028)],#[40822,22390,18432,16384,10240,4096,2048,0]],(-16),(-243338),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-8890),(-6350),(-3810),(-1270),1270,3810,6350,8890]),(-43),10426,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[5376,3840,2304,768,(-768),(-2304),(-3840),(-5376)]),(-37),(-768),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-34475),(-24625),(-14775),(-4925),4925,14775,24625,34475]),(-40),53346,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19082),(-13630),(-8178),(-2726),2726,8178,13630,19082]),(-28),(-1356),2^60⟩),(⟨EasternCensus.owner61,false,#[#[0,4096,0,7620,11716,9905,5809,(-6479)],#[6479,(-5809),(-7620),18549,4096,0,4096,0]],(-12),4096,2^60⟩,⟨EasternCensus.owner61,true,#[#[400544,396448,408590,412686,415978,420074,415978,405597],#[0,4096,7388,19530,43303,19530,15434,3146]],(-10),420074,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[21311,104841,2165,(-6027),0,8192,0,8192],#[(-93673),260489,(-93673),(-85481),(-79455),(-87647),0,(-106792)]],(-14),(-85482),2^60⟩,⟨EasternCensus.owner67,true,#[#[170828,172459,164267,156075,164267,188843,197035,188843],#[(-24576),(-32768),(-8192),0,8192,0,(-8192),(-6561)]],(-14),164267,2^60⟩),(⟨EasternCensus.owner68,false,#[#[101062,256553,130895,172291,193932,202124,223765,231957],#[(-101062),(-79421),(-71229),(-29833),(-8192),0,63605,29833],#[(-261790),(-240149),(-231957),(-193496),(-162815),(-147793),(-139087),(-130895)]],(-28),0,2^60⟩,⟨EasternCensus.owner68,true,#[#[540610,516034,641672,483266,458690,434114,487597,401346],#[(-262082),(-286658),(-294850),(-319426),(-344002),(-368578),(-376770),(-401346)],#[114688,90112,81920,73728,49152,8192,0,(-24576)]],(-14),237568,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-574184),(-574184),(-574184),(-574184),(-574184),(-574184),(-574184),(-574184)],#[61164,0,0,0,0,0,0,61164],#[590292,570088,570088,570088,590568,570088,570088,587531]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[1432016,1432016,1432016,1432016,1432016,1432016,1432016,1432016],#[0,0,0,0,0,0,0,61164],#[3017,0,0,0,2761,0,0,6282]],(-21),1436112,2^60⟩),(⟨EasternCensus.owner71,false,#[#[0,282718,54976,67264,67264,54976,30400,(-6464)],#[(-54976),(-24576),0,104448,12288,0,9494,(-60853)]],(-7),13824,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-122880),(-73728),(-36864),(-12288),0,0,(-12288),(-12288)],#[(-36864),0,24576,230711,36864,36864,24576,73728]],(-21),26112,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1062,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[834792,834792,834792,834792,834792,834792,834792,834792],#[(-12288),(-12288),(-12288),0,(-12288),(-12288),(-12288),(-12288)],#[513492,513492,513492,513492,513492,513492,513492,513492]],(-21),1340604,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-47674),(-23098),0,24576,24576,0,(-49152),(-122880)],#[(-24576),0,23098,130425,134443,23098,(-26054),(-48212)]],(-7),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-91665),(-56340),(-31764),(-7188),(-7188),(-7188),0,(-80916)],#[0,0,24576,170493,174790,84477,59901,14014]],(-9),(-4116),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[446932,453907,443667,433427,439985,450225,439985,447463],#[6444,13922,3682,13922,20480,10240,0,6975]],(-14),453907,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),0,(-10240),(-10771),(-531),(-9023),3265],#[(-1217),9023,531,10771,10240,0,43435,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner76,false,#[#[325356,36864,14336,8192,8192,14336,43008,65536],#[(-65536),(-36864),0,(-8192),(-8192),0,(-36864),48876]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[6144,28672,6144,0,0,6144,34816,28672],#[0,0,36864,28672,28672,36864,0,85740]],(-14),28672,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[48583,21542,0,(-20480),0,(-1593),18887,45396],#[(-125324),(-104844),(-84364),(-85957),(-65477),(-85957),(-106437),(-127980)]],(-14),(-85958),2^60⟩,⟨EasternCensus.owner77,true,#[#[48982,18887,(-1593),824,(-19656),0,21542,55965],#[(-61678),(-40136),(-19656),0,(-20480),(-18063),(-38543),(-34521)]],(-14),(-19656),2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-21607),(-9319),(-21607),(-11757),531,(-11757),531],#[(-27231),150508,(-27231),(-14943),(-5093),(-17381),(-5093),(-17381)]],(-14),(-26700),2^60⟩,⟨EasternCensus.owner78,true,#[#[426141,413853,423380,411092,410561,422849,435137,429407],#[0,(-5730),6558,18846,18315,6027,15553,3265]],(-14),429406,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[(-24990),(-6558),(-24990),(-6558),0,(-18432),(-8647),11874],#[(-34775),548787,(-6558),(-24990),(-18432),0,(-18432),0]],(-14),(-24990),2^60⟩,⟨EasternCensus.owner79,true,#[#[209585,194949,213381,194949,194418,212850,231282,212850],#[18432,0,18432,36864,239616,17901,36333,43069]],(-14),231282,2^60⟩),(⟨EasternCensus.owner81,false,#[#[1658044,1449424,1420752,1396176,1396176,1424848,1449424,1437412],#[(-16660),(-28672),(-4096),24576,24576,0,(-28672),(-16660)]],(-14),1420752,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-591316),(-579304),(-603880),(-632552),(-632552),(-603880),(-579304),(-591316)],#[591316,579304,603880,632552,632552,603880,579304,591316]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[0,(-13568),(-44288),(-68864),(-68864),(-42753),(-12033),171007],#[(-531),12033,44288,68864,68864,44288,13568,0]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1043156,859112,828392,803816,802281,828392,859112,1043156],#[495828,508392,539112,565223,563688,539112,508392,495828]],(-14),1367504,2^60⟩),(⟨EasternCensus.owner83,false,#[#[142104,431439,96217,79833,30681,0,(-16384),(-40987)],#[(-191473),97862,(-232460),(-248844),(-279525),(-328677),(-303096),(-374564)]],(-14),(-232460),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-112635),(-96251),(-79867),0,(-35737),(-19353),1931,18315],#[0,21284,37668,54052,81797,98181,114565,133884]],(-14),18314,2^60⟩)))
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,259732,156712,500460,188878,527313,391168,1013483,164864,3118080,155648,2227200,1013484,1642861,1013480,1014104,1013480,3325952,897805,1013480,159744,4887552,445406,1013480,1013480,1358202,1013480,6974464,1013480,1013488,460800,356352,2124800,6773760,32768,396288,443392,4849664,32768,5152768,32768,1013479,1345863,321536,32768,7275520,188878,1013487,1013480,1013479,32768,1922595,527186,4963328,1013480,1013480,32768,8881152,32768,1013480,1636189,1013488],#[0,2846396,1942720,1548012,1550773,1955738,2895078,0,0,0,897024,602112,602112,897024,0,0,1922306,897024,360448,131072,131072,360448,897024,1983612,1548012,602112,131072,0,0,131072,602112,1548012,1551305,602112,131072,0,0,131072,602112,1554570,1929924,897024,360980,131072,131072,360448,897024,0,0,1549074,897024,603648,602112,897024,1564356,2997040,0,2837001,0,1548543,1548012,1949448,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank9,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank28,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975835772632190
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-3292)⟩,⟨1,1,3292⟩),(5,⟨1,1,532⟩,⟨1,1,(-532)⟩),(7,⟨1,1,2540⟩,⟨1,1,(-1536)⟩),(8,⟨1,1,9850⟩,⟨1,1,5452⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m147,m147,m147,m147,m147,m147,m147,m147,m147,m147,m147,m2,m147,m117,m147,m147,m147,m147,m147,m53,m147,m147,m147,m4,m147,m147,m147,m147,m147,m5,m147,m147,m147,m147,m148,m7,m147,m147,m147,m89,m147,m87,m147,m147,m147,m147,m147,m10,m147,m147,m147,m147,m147,m147,m147,m9,m147,m147,m147,m12,m147,m147,m147,m147]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-3292) #[0,11522,23044,34566,46088,57610,69132,80654,92176]) (.straight 1 3292 #[0,(-11522),(-23044),(-34566),(-46088),(-57610),(-69132),(-80654),(-92176)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 532 #[0,(-1862),(-3724),(-5586),(-7448),(-9310),(-11172),(-13034)]) (.straight 1 (-532) #[0,1862,3724,5586,7448,9310,11172,13034]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[16384,14336,12288,10240,8192,6144,4096,2048,0,(-2048),(-4096),(-6144),(-8192),(-10240),(-12288)]) (.tiny #[(-233374),(-237332),(-241566),(-247434),(-249482),(-255626),(-259860),(-263818),(-267776),(-273920),(-277878),(-282112),(-286070),(-290028),(-263818)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2540 #[0,(-8890),(-17780),(-26670),(-35560),(-44450)]) (.straight 1 (-1536) #[0,5376,10752,16128,21504,26880]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9850 #[0,(-34475),(-68950),(-103425),(-137900)]) (.straight 1 5452 #[0,(-19082),(-38164),(-57246),(-76328)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,21641,29833,51474,59666,101062,122703,130895,152536,160728,202124,223765,231957,253598,261790]) (.tiny #[278528,253952,229376,221184,196608,172032,147456,139264,114688,90112,65536,57344,32768,24576,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-574184),(-574184),(-4096)]) (.straight 1 0 #[0,1432016,1432016,1432016]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,834792,822504,1335996]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart93e0ebf8be
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart36edc11e76
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[4095,2925,1755,585,(-585),(-1755),(-2925),(-4095)]),(-58),(-1170),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-4095),(-2925),(-1755),(-585),585,1755,2925,4095]),(-66),5850,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-13934),(-18139),(-22345),(-26551),(-30757),(-34962),(-39168),0],#[0,(-4206),(-8411),(-12617),(-16823),(-21029),(-25234),(-29440)],#[33207,29001,24795,20590,125806,10240,0,(-14336)]],(-6),4498,2^60⟩,⟨EasternCensus.owner34,true,#[#[26551,21467,16384,10240,0,(-6144),(-16384),(-21467)],#[74642,64402,59319,54235,48091,37851,31707,21467],#[(-164535),(-169618),(-174702),(-180846),0,(-197230),(-207470),(-212553)]],(-16),(-124636),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-38402),(-27430),(-16458),(-5486),5486,16458,27430,38402]),(-40),58956,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-28),(-8192),2^60⟩),(⟨EasternCensus.owner67,false,#[#[157696,149504,157696,149504,160914,169106,160914,169984],#[(-101376),(-13019),(-101376),(-23552),(-12142),(-89966),0,(-89966)]],(-14),67730,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-19895),(-12288),(-4096),(-12288),(-24576),(-8192),0,(-2926)],#[(-13458),(-16384),0,80165,0,(-12288),(-4096),3511]],(-14),(-16384),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[0,(-83968),(-75776),(-67584),(-59392),(-51200),(-43008),(-34816)],#[(-22528),41691,(-6144),2048,10240,18432,26624,34816],#[(-32768),18871,(-16384),14629,0,8192,16384,24576]],(-28),(-32768),2^60⟩,⟨EasternCensus.owner68,true,#[#[80311,70949,61586,26039,0,(-9362),8192,(-58514)],#[(-80311),(-106350),(-126683),(-136046),(-160622),(-200411),(-209774),(-219136)],#[137655,111616,91282,83090,58514,17554,8192,0]],(-14),(-29989),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-12288),0,(-12288),(-12288),(-12288),(-12288),(-12288),(-12288)],#[624786,624786,624786,624786,630930,624786,624786,624786],#[555008,537746,537746,537746,537746,537746,537746,555008]],(-21),1154340,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[52078,0,0,0,6144,0,0,59392],#[17262,0,0,0,0,0,0,18432]],(-21),4096,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-49152),(-24576),0,12288,31963,0,(-24576),(-7131)],#[(-49152),(-24576),0,12288,12288,0,(-24576),(-61440)]],(-7),(-35328),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,61440,130779,124343,85431,97719,111835],#[(-649106),(-612242),(-587666),(-381586),(-561262),(-548974),(-548974),(-537271)]],(-21),(-462007),2^60⟩),(⟨EasternCensus.owner72,false,#[#[110592,110592,110592,110592,110592,110592,110592,110592],#[33646,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),115200,2^60⟩,⟨EasternCensus.owner72,true,#[#[693394,693394,693394,693394,693394,693394,693394,693394],#[0,0,0,0,0,0,0,0],#[478208,478208,478208,478208,478208,478208,478208,479378]],(-21),1176210,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-24576),0,6437,31013,31013,14336,(-42715),(-24576)],#[(-125513),5559,(-94501),16091,(-69925),(-94501),0,(-125513)]],(-7),(-91429),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-86309),0,(-55296),(-30720),(-30720),(-47104),(-51200),(-85138)],#[(-141605),(-157989),(-93330),0,0,(-102400),(-126976),(-140434)]],(-9),(-185637),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-2048),20480,(-2048),0,0,(-2048),26624,299886],#[(-49152),(-20480),2048,0,0,2048,(-20480),56174]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[54126,82798,54126,56174,56174,54126,76654,54126],#[0,(-76654),(-54126),(-56174),(-56174),(-54126),(-76654),(-54126)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[35621,0,11045,5486,28599,5486,25966,42642],#[0,16677,37157,16677,37157,31598,42642,22162]],(-14),42642,2^60⟩,⟨EasternCensus.owner77,true,#[#[552009,512000,524507,544987,537966,523630,544110,564590],#[(-26624),(-6144),14336,0,(-7022),13458,25966,22821]],(-14),537965,2^60⟩),(⟨EasternCensus.owner78,false,#[#[389266,376978,389266,376978,388389,400677,389559,401847],#[(-51931),(-39643),(-50761),(-38473),(-27063),(-39351),(-27063),(-39351)]],(-14),349915,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-12581),(-13458),(-1170),(-13458),(-26039),(-13751),(-1463),0],#[(-13458),(-11995),293,12581,9070,(-12288),0,1170]],(-14),(-13458),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[176859,98450,116882,135314,146725,151259,169691,189440],#[(-146615),(-128183),(-109751),0,(-93806),(-75374),(-56942),(-75374)]],(-14),41508,2^60⟩,⟨EasternCensus.owner79,true,#[#[24283,12837,(-5595),(-5851),(-18432),0,18432,36864],#[(-55296),(-36864),(-18432),0,(-12581),(-12837),(-31269),(-6875)]],(-14),(-18432),2^60⟩),(⟨EasternCensus.owner81,false,#[#[838949,841874,813202,790674,790674,813202,841874,838949],#[2926,0,28672,51200,51200,28672,0,2926]],(-14),841874,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-4096),0,(-28672),(-51200),(-51200),(-28672),0,(-2926)],#[529408,526482,555154,577682,577682,555154,526482,530578]],(-14),526482,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[174958,0,(-30720),(-61440),(-61440),(-30720),0,21650],#[446318,467968,498688,529408,529408,498688,467968,446318]],(-14),467968,2^60⟩,⟨EasternCensus.owner82,true,#[#[1000448,825490,794770,764050,764050,794770,825490,847141],#[0,21650,52370,83090,83090,52370,21650,1170]],(-14),847140,2^60⟩),(⟨EasternCensus.owner83,false,#[#[27355,10971,0,7607,1024,(-46080),(-62464),(-86016)],#[0,(-16384),(-39936),(-56320),(-93623),(-86016),(-96987),(-113371)]],(-14),(-86016),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-52955),(-23991),(-7607),52955,0,16384,32768,49152],#[(-442441),(-426057),(-409673),(-350281),(-351744),(-385682),(-356718),(-340334)]],(-14),(-393289),2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.two ⟨9,49,#[19,29,39,59],#[0,21650,9362,0,0,4096,0,0,0,0,40082,9362,95378,9362,4096,0,(-7022),(-11118),197778,312466,312466,21650,9362,(-11118),0,95378,312466,525458,525458,312466,95378,1170,0,0,312466,525458,525458,312466,95378,12581,12288,8192,197778,312466,312466,197778,16384,0,0,12581,4096,16384,95378,16384,17115,415159,0,8192,0,12581,0,(-4096),0,0],#[0,(-340626),(-344722),(-298496),(-291474),(-352914),(-357010),0,0,0,(-125586),(-344722),32987,(-340626),(-344722),0,(-358181),(-373394),175470,386414,393435,(-336530),(-340626),(-348965),(-288549),(-366373),392558,701806,708827,393435,0,(-336823),(-309029),11630,372078,681326,688347,372955,(-20480),(-345893),(-344722),(-340626),181029,0,398994,181906,(-152137),0,0,(-322414),(-151552),0,7022,(-345893),(-349989),(-194560),0,(-340626),0,(-308078),(-313637),(-366373),0,0],2,4,(-336531)⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,19017,8777,0,0,(-21943),(-32183),0,0,0,31890,8777,(-21943),(-32183),(-9070),0,29257,19017,181394,19017,(-11703),(-21943),1170,11410,0,83090,291986,500882,500882,(-10240),(-9070),1170,0,19017,291986,500882,500882,291986,2341,12581,10240,10240,181394,291986,291986,30720,12581,0,0,12581,30720,40960,83090,20480,17115,12581,0,12581,0,12581,0,10240,0,0],#[0,78409,(-21943),(-11703),(-12873),(-34523),(-24283),0,0,0,(-32183),0,0,(-34523),(-24283),0,(-34523),(-24283),435346,(-52663),(-62903),431835,(-21943),(-21943),(-4681),273847,612645,0,884736,609134,0,(-11703),(-3511),0,613815,887077,885906,(-51200),0,878,(-23113),0,438857,0,612645,(-40960),(-30720),0,0,10240,159451,275017,0,(-30720),(-40960),(-51200),0,20480,0,0,(-4681),(-20480),0,0],0,0,(-11703)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253366,155648,483474,183296,550110,397312,611475,164864,3118080,155648,2227200,987283,924894,143360,1387338,987282,3325952,914579,585874,199534,4887552,987283,987282,987282,1365870,987282,6974464,987282,1208981,466944,987282,573293,6773760,32768,414720,449536,4849664,32768,5152768,32768,987284,1358265,253074,32768,7275520,183296,824980,987282,987284,32768,987285,534674,4963328,987282,987282,32768,8881152,32768,987282,1381965,987285],#[0,2843207,1933018,1538926,1538926,1923949,2874218,0,0,0,890880,602112,602112,890880,1543021,0,1915757,890880,360448,131072,131072,360448,890880,1974417,1538926,602112,131072,0,0,131072,602112,1540096,1538926,602112,131072,0,0,131072,602112,1551507,1923657,890880,360448,131072,131072,360448,890880,0,0,1551507,890880,602112,602112,890880,1556041,2986276,0,2854617,0,1551507,1538926,1936238,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,bank10,bank11,bank12,bank13,bank14,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank20,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank22,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank28,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank30,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17293822562643460071,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4250975835772648574
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1170)⟩,⟨1,1,1170⟩),(8,⟨1,1,10972⟩,⟨1,1,12288⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠14 ∧ s≠24 ∧ s≠31 ∧ s≠32 ∧ s≠60) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠14 ∧ s≠24 ∧ s≠31 ∧ s≠32 ∧ s≠60 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m149,m149,m149,m149,m149,m149,m149,m149,m149,m149,m149,m2,m149,m117,m149,m149,m149,m149,m149,m53,m149,m149,m149,m4,m149,m149,m149,m149,m149,m5,m149,m149,m149,m149,m150,m7,m149,m149,m149,m89,m149,m87,m149,m149,m149,m149,m149,m10,m149,m149,m149,m149,m149,m149,m149,m9,m149,m149,m149,m12,m149,m149,m149,m149]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1170) #[0,4095,8190,12285,16380,20475,24570,28665,32760]) (.straight 1 1170 #[0,(-4095),(-8190),(-12285),(-16380),(-20475),(-24570),(-28665),(-32760)]) rfl rfl rfl EasternCensus.covers17,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-13934),(-18140),(-22345),(-26551),(-30757),(-34963),(-39168),(-43374),(-47580),(-51786),(-55991),(-60197),(-64402),(-68608),(-29440)]) (.tiny #[101193,90953,85869,80786,74642,64402,58258,48018,42934,37851,31707,21467,15323,5083,0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 10972 #[0,(-38402),(-76804),(-115206),(-153608)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8192 #[0,(-92160),(-114688),(-147456)]) (.tiny #[0,(-26039),(-46372),(-55735),(-80311),(-120100),(-129463),(-138825),(-174372),(-200411),(-209774),(-219136),(-258925),(-268288),(-277650)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,(-12288),612498,1150244]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,110592,110592,110592]) (.straight 1 0 #[0,693394,693394,1171602]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
BoundBooks.ordinary 22 bank22,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart36edc11e76
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart073451e930
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart073451e930.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart073451e930
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart073451e930
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=13) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart073451e930
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6f567e86f3
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137605+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart6f567e86f3.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137605+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart6f567e86f3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6f567e86f3
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=10) : original q≤550420:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137605 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart6f567e86f3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6477ec76fe
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137603+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart6477ec76fe.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137603+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart6477ec76fe
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6477ec76fe
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=17) : original q≤550412:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137603 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart6477ec76fe
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5f1dead8d1
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart5f1dead8d1.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137600+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart5f1dead8d1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5f1dead8d1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=12) : original q≤550400:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137600 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart5f1dead8d1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart555c7f0da7
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart555c7f0da7.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137600+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart555c7f0da7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart555c7f0da7
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=41) : original q≤550400:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137600 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart555c7f0da7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart258a7cb6f6
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart258a7cb6f6.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137600+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart258a7cb6f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart258a7cb6f6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (h9:q 8=11) : original q≤550400:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137600 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart258a7cb6f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd978ba2b1a
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartd978ba2b1a.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartd978ba2b1a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd978ba2b1a
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=24) (omit9:q 8≠10 ∧ q 8≠11 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17 ∧ q 8≠41) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit9)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartd978ba2b1a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad8c364bf3
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartad8c364bf3.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137602+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartad8c364bf3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad8c364bf3
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=3) (h9:q 8=10) : original q≤550408:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137602 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartad8c364bf3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7e1d489e9e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart7e1d489e9e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart7e1d489e9e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7e1d489e9e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=3) (h9:q 8=13) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart7e1d489e9e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart01769794b0
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart01769794b0.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137608+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart01769794b0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart01769794b0
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=3) (h9:q 8=22) : original q≤550432:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137608 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart01769794b0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart2a9b4bfca1.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=3) (omit9:q 8≠10 ∧ q 8≠13 ∧ q 8≠22) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit9)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart2a9b4bfca1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart26db6c03f0
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart26db6c03f0.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart26db6c03f0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart26db6c03f0
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=60) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart26db6c03f0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart63b4d5e3b5.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=4) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart63b4d5e3b5
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart93e0ebf8be
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart93e0ebf8be.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137607+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart93e0ebf8be
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart93e0ebf8be
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=14) : original q≤550428:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137607 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart93e0ebf8be
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart36edc11e76
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart36edc11e76.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart36edc11e76
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart36edc11e76
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠14 ∧ q 34≠24 ∧ q 34≠31 ∧ q 34≠32 ∧ q 34≠60) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart36edc11e76
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch2aaabbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=13):original q≤550468:=by
 exact le_trans (ActualChart073451e930.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=10):original q≤550468:=by
 exact le_trans (ActualChart6f567e86f3.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=17):original q≤550468:=by
 exact le_trans (ActualChart6477ec76fe.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbabbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=12):original q≤550468:=by
 exact le_trans (ActualChart5f1dead8d1.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbabbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=41):original q≤550468:=by
 exact le_trans (ActualChart555c7f0da7.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbabbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (p9:q 8=11):original q≤550468:=by
 exact le_trans (ActualChart258a7cb6f6.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbabbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠10 ∧ q 8≠11 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17 ∧ q 8≠41):original q≤550468:=by
 exact le_trans (ActualChartd978ba2b1a.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aaabbabbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠10 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17 ∧ q 8≠41):original q≤550468:=by
 by_cases e:q 8=11
 · exact pricedBranch2aaabbabbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbabbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbabbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠10 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17):original q≤550468:=by
 by_cases e:q 8=41
 · exact pricedBranch2aaabbabbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbabbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠10 ∧ q 8≠13 ∧ q 8≠17):original q≤550468:=by
 by_cases e:q 8=12
 · exact pricedBranch2aaabbabbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbabbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠10 ∧ q 8≠13):original q≤550468:=by
 by_cases e:q 8=17
 · exact pricedBranch2aaabbabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24) (o9:q 8≠13):original q≤550468:=by
 by_cases e:q 8=10
 · exact pricedBranch2aaabbaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=24):original q≤550468:=by
 by_cases e:q 8=13
 · exact pricedBranch2aaabbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aaabbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (p9:q 8=10):original q≤550468:=by
 exact le_trans (ActualChartad8c364bf3.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (p9:q 8=13):original q≤550468:=by
 exact le_trans (ActualChart7e1d489e9e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (p9:q 8=22):original q≤550468:=by
 exact le_trans (ActualChart01769794b0.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (o9:q 8≠10 ∧ q 8≠13 ∧ q 8≠22):original q≤550468:=by
 exact le_trans (ActualChart2a9b4bfca1.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aaabbbabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (o9:q 8≠10 ∧ q 8≠13):original q≤550468:=by
 by_cases e:q 8=22
 · exact pricedBranch2aaabbbabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3) (o9:q 8≠10):original q≤550468:=by
 by_cases e:q 8=13
 · exact pricedBranch2aaabbbaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=3):original q≤550468:=by
 by_cases e:q 8=10
 · exact pricedBranch2aaabbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aaabbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=60):original q≤550468:=by
 exact le_trans (ActualChart26db6c03f0.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=4):original q≤550468:=by
 exact le_trans (ActualChart63b4d5e3b5.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=14):original q≤550468:=by
 exact le_trans (ActualChart93e0ebf8be.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaabbbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠14 ∧ q 34≠24 ∧ q 34≠31 ∧ q 34≠32 ∧ q 34≠60):original q≤550468:=by
 exact le_trans (ActualChart36edc11e76.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aaabbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠24 ∧ q 34≠31 ∧ q 34≠32 ∧ q 34≠60):original q≤550468:=by
 by_cases e:q 34=14
 · exact pricedBranch2aaabbbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠3 ∧ q 34≠24 ∧ q 34≠31 ∧ q 34≠32 ∧ q 34≠60):original q≤550468:=by
 by_cases e:q 34=4
 · exact pricedBranch2aaabbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠3 ∧ q 34≠24 ∧ q 34≠31 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 34=60
 · exact pricedBranch2aaabbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠24 ∧ q 34≠31 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 34=3
 · exact pricedBranch2aaabbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (o35:q 34≠31 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 34=24
 · exact pricedBranch2aaabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
theorem printedThirtyFiveOffThePairInTheEasternSeatSixtyTwoRoom(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62)(p14:q 13=9)(p40:q 39=15)(p56:q 55=8)(p20:q 19=58)(outside:q 34≠31 ∧ q 34≠32):original q≤550468:=pricedBranch2aaabb q p60 p30 p48 p36 p24 p12 p42 p14 p40 p56 p20 outside
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.printedThirtyFiveOffThePairInTheEasternSeatSixtyTwoRoom
