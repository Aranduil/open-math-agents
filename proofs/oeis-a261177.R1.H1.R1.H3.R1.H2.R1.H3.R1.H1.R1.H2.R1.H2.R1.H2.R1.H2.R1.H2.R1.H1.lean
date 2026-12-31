import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def owner1:Donors:=⟨#[1,3,5,7,9,13,15,17,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[11,19,23,29,35,39,41,47,55,59],#[22,0,22,1,22,2,22,3,22,4,22,22,22,5,22,6,22,7,22,22,22,8,22,22,22,9,22,10,22,22,22,11,22,12,22,22,22,13,22,22,22,22,22,14,22,15,22,22,22,16,22,17,22,18,22,22,22,19,22,22,22,20,22,21]⟩
def owner3:Donors:=⟨#[1,3,5,9,13,15,17,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[7,11,19,23,29,35,39,41,47,55,59],#[21,0,21,1,21,2,21,21,21,3,21,21,21,4,21,5,21,6,21,21,21,7,21,21,21,8,21,9,21,21,21,10,21,11,21,21,21,12,21,21,21,21,21,13,21,14,21,21,21,15,21,16,21,17,21,21,21,18,21,21,21,19,21,20]⟩
def owner4:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,53,56,62],#[11,23,29,35,41,47,59],#[14,14,0,14,14,1,14,14,2,14,14,14,14,14,3,14,14,4,14,14,5,14,14,14,14,14,6,14,14,14,14,14,7,14,14,14,14,14,8,14,14,14,14,14,9,14,14,14,14,14,10,14,14,11,14,14,12,14,14,14,14,14,13,14]⟩
def owner5:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,56,62],#[11,23,29,35,41,47,53,59],#[13,13,0,13,13,1,13,13,2,13,13,13,13,13,3,13,13,4,13,13,5,13,13,13,13,13,6,13,13,13,13,13,7,13,13,13,13,13,8,13,13,13,13,13,9,13,13,13,13,13,10,13,13,13,13,13,11,13,13,13,13,13,12,13]⟩
def owner7:Donors:=⟨#[2,5,8,14,17,20,26,32,38,50,56,62],#[11,23,29,35,41,44,47,53,59],#[12,12,0,12,12,1,12,12,2,12,12,12,12,12,3,12,12,4,12,12,5,12,12,12,12,12,6,12,12,12,12,12,7,12,12,12,12,12,8,12,12,12,12,12,12,12,12,12,12,12,9,12,12,12,12,12,10,12,12,12,12,12,11,12]⟩
def owner8:Donors:=⟨#[2,5,8,14,20,26,32,38,50,56,62],#[11,17,23,29,35,41,44,47,53,59],#[11,11,0,11,11,1,11,11,2,11,11,11,11,11,3,11,11,11,11,11,4,11,11,11,11,11,5,11,11,11,11,11,6,11,11,11,11,11,7,11,11,11,11,11,11,11,11,11,11,11,8,11,11,11,11,11,9,11,11,11,11,11,10,11]⟩
def owner9:Donors:=⟨#[3,15,19,27,31,43,51,63],#[7,11,23,35,39,47,55,59],#[8,8,8,0,8,8,8,8,8,8,8,8,8,8,8,1,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner10:Donors:=⟨#[3,15,27,31,43,51,63],#[7,11,19,23,35,39,47,55,59],#[7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,7,2,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def owner11:Donors:=⟨#[3,19,27,31,39,43,51,63],#[7,11,15,23,35,47,55,59],#[8,8,8,0,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner12:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def owner13:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def owner15:Donors:=⟨#[3,7,15,19,27,31,43,51,63],#[11,23,35,39,47,55,59],#[9,9,9,0,9,9,9,1,9,9,9,9,9,9,9,2,9,9,9,3,9,9,9,9,9,9,9,4,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8]⟩
def owner16:Donors:=⟨#[3,7,15,27,31,39,43,51,63],#[11,19,23,35,47,55,59],#[9,9,9,0,9,9,9,1,9,9,9,9,9,9,9,2,9,9,9,9,9,9,9,9,9,9,9,3,9,9,9,4,9,9,9,9,9,9,9,5,9,9,9,6,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8]⟩
def owner17:Donors:=⟨#[3,7,15,27,31,43,51,63],#[11,19,23,35,39,47,55,59],#[8,8,8,0,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,8,8,8,3,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner23:Donors:=⟨#[4,9,14,19,24,34,39,44,49,54],#[29,59],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,3,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,8,10,10,10,10,9,10,10,10,10,10,10,10,10,10]⟩
def owner24:Donors:=⟨#[4,9,14,19,24,34,39,49,54],#[29,44,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,6,9,9,9,9,9,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner25:Donors:=⟨#[4,9,14,19,24,34,44,49,54],#[29,39,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner26:Donors:=⟨#[4,9,14,19,24,34,44,54],#[29,39,49,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner31:Donors:=⟨#[4,9,14,24,34,44,49,54],#[19,29,39,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner32:Donors:=⟨#[4,9,14,24,44,49,54],#[19,29,34,39,59],#[7,7,7,7,0,7,7,7,7,1,7,7,7,7,2,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner33:Donors:=⟨#[9,14,24,34,44,49,54],#[4,19,29,39,59],#[7,7,7,7,7,7,7,7,7,0,7,7,7,7,1,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner34:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def owner35:Donors:=⟨#[5,17],#[11,23,29,35,41,47,53,59],#[2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner36:Donors:=⟨#[13,20,27,34,48,62],#[6,41,55],#[6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner37:Donors:=⟨#[6,13,20,27,34,48,62],#[41,55],#[7,7,7,7,7,7,0,7,7,7,7,7,7,1,7,7,7,7,7,7,2,7,7,7,7,7,7,3,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7]⟩
def owner38:Donors:=⟨#[6,13,20,27,48,62],#[34,41,55],#[6,6,6,6,6,6,0,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner41:Donors:=⟨#[15,31,63],#[7,23,39,47,55],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner42:Donors:=⟨#[31,39,63],#[7,15,23,47,55],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner43:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def owner44:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def owner46:Donors:=⟨#[7,15,31,63],#[23,39,47,55],#[4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]⟩
def owner47:Donors:=⟨#[7,31,39,63],#[15,23,47,55],#[4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]⟩
def owner49:Donors:=⟨#[17,26,62],#[8,35,44,53],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def owner50:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def owner52:Donors:=⟨#[8,17,26,62],#[35,44,53],#[4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4]⟩
def owner53:Donors:=⟨#[8,26,44,62],#[17,35,53],#[4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4]⟩
def owner54:Donors:=⟨#[8,26,62],#[17,35,44,53],#[3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def owner57:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner58:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner59:Donors:=⟨#[9,19],#[29,39,49,59],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner60:Donors:=⟨#[9,39,49],#[19,29,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner61:Donors:=⟨#[9,49],#[19,29,39,59],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner62:Donors:=⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def owner63:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner64:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def owner65:Donors:=⟨#[13,27],#[41,55],#[2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner67:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner68:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner69:Donors:=⟨#[31,63],#[15,47],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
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
theorem covers1 : owner1.truth (ownerFrame owner1) 2 := by decide +kernel
theorem covers3 : owner3.truth (ownerFrame owner3) 2 := by decide +kernel
theorem covers4 : owner4.truth (ownerFrame owner4) 3 := by decide +kernel
theorem covers5 : owner5.truth (ownerFrame owner5) 3 := by decide +kernel
theorem covers7 : owner7.truth (ownerFrame owner7) 3 := by decide +kernel
theorem covers8 : owner8.truth (ownerFrame owner8) 3 := by decide +kernel
theorem covers9 : owner9.truth (ownerFrame owner9) 4 := by decide +kernel
theorem covers10 : owner10.truth (ownerFrame owner10) 4 := by decide +kernel
theorem covers11 : owner11.truth (ownerFrame owner11) 4 := by decide +kernel
theorem covers12 : owner12.truth (ownerFrame owner12) 4 := by decide +kernel
theorem covers13 : owner13.truth (ownerFrame owner13) 4 := by decide +kernel
theorem covers15 : owner15.truth (ownerFrame owner15) 4 := by decide +kernel
theorem covers16 : owner16.truth (ownerFrame owner16) 4 := by decide +kernel
theorem covers17 : owner17.truth (ownerFrame owner17) 4 := by decide +kernel
theorem covers23 : owner23.truth (ownerFrame owner23) 5 := by decide +kernel
theorem covers24 : owner24.truth (ownerFrame owner24) 5 := by decide +kernel
theorem covers25 : owner25.truth (ownerFrame owner25) 5 := by decide +kernel
theorem covers26 : owner26.truth (ownerFrame owner26) 5 := by decide +kernel
theorem covers31 : owner31.truth (ownerFrame owner31) 5 := by decide +kernel
theorem covers32 : owner32.truth (ownerFrame owner32) 5 := by decide +kernel
theorem covers33 : owner33.truth (ownerFrame owner33) 5 := by decide +kernel
theorem covers34 : owner34.truth (ownerFrame owner34) 6 := by decide +kernel
theorem covers35 : owner35.truth (ownerFrame owner35) 6 := by decide +kernel
theorem covers36 : owner36.truth (ownerFrame owner36) 7 := by decide +kernel
theorem covers37 : owner37.truth (ownerFrame owner37) 7 := by decide +kernel
theorem covers38 : owner38.truth (ownerFrame owner38) 7 := by decide +kernel
theorem covers41 : owner41.truth (ownerFrame owner41) 8 := by decide +kernel
theorem covers42 : owner42.truth (ownerFrame owner42) 8 := by decide +kernel
theorem covers43 : owner43.truth (ownerFrame owner43) 8 := by decide +kernel
theorem covers44 : owner44.truth (ownerFrame owner44) 8 := by decide +kernel
theorem covers46 : owner46.truth (ownerFrame owner46) 8 := by decide +kernel
theorem covers47 : owner47.truth (ownerFrame owner47) 8 := by decide +kernel
theorem covers49 : owner49.truth (ownerFrame owner49) 9 := by decide +kernel
theorem covers50 : owner50.truth (ownerFrame owner50) 9 := by decide +kernel
theorem covers52 : owner52.truth (ownerFrame owner52) 9 := by decide +kernel
theorem covers53 : owner53.truth (ownerFrame owner53) 9 := by decide +kernel
theorem covers54 : owner54.truth (ownerFrame owner54) 9 := by decide +kernel
theorem covers57 : owner57.truth (ownerFrame owner57) 10 := by decide +kernel
theorem covers58 : owner58.truth (ownerFrame owner58) 10 := by decide +kernel
theorem covers59 : owner59.truth (ownerFrame owner59) 10 := by decide +kernel
theorem covers60 : owner60.truth (ownerFrame owner60) 10 := by decide +kernel
theorem covers61 : owner61.truth (ownerFrame owner61) 10 := by decide +kernel
theorem covers62 : owner62.truth (ownerFrame owner62) 11 := by decide +kernel
theorem covers63 : owner63.truth (ownerFrame owner63) 13 := by decide +kernel
theorem covers64 : owner64.truth (ownerFrame owner64) 14 := by decide +kernel
theorem covers65 : owner65.truth (ownerFrame owner65) 14 := by decide +kernel
theorem covers67 : owner67.truth (ownerFrame owner67) 15 := by decide +kernel
theorem covers68 : owner68.truth (ownerFrame owner68) 16 := by decide +kernel
theorem covers69 : owner69.truth (ownerFrame owner69) 16 := by decide +kernel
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
def m0:MaskCensus.Menu:=⟨6809020417676672636,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m1:MaskCensus.Menu:=⟨2147483648,[31],by decide +kernel⟩
def m2:MaskCensus.Menu:=⟨140737488355328,[47],by decide +kernel⟩
def m3:MaskCensus.Menu:=⟨2305843009213693952,[61],by decide +kernel⟩
def m4:MaskCensus.Menu:=⟨281474976710656,[48],by decide +kernel⟩
def m5:MaskCensus.Menu:=⟨9223372036854775808,[63],by decide +kernel⟩
def m6:MaskCensus.Menu:=⟨4294967296,[32],by decide +kernel⟩
def m7:MaskCensus.Menu:=⟨72057594037927936,[56],by decide +kernel⟩
def m8:MaskCensus.Menu:=⟨36028797018963968,[55],by decide +kernel⟩
def m9:MaskCensus.Menu:=⟨256,[8],by decide +kernel⟩
def m10:MaskCensus.Menu:=⟨128,[7],by decide +kernel⟩
def m11:MaskCensus.Menu:=⟨2,[1],by decide +kernel⟩
def m12:MaskCensus.Menu:=⟨1,[0],by decide +kernel⟩
def m13:MaskCensus.Menu:=⟨6809020421971639916,[2,3,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m14:MaskCensus.Menu:=⟨16,[4],by decide +kernel⟩
def m15:MaskCensus.Menu:=⟨6809020421971639924,[2,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m16:MaskCensus.Menu:=⟨8,[3],by decide +kernel⟩
def m17:MaskCensus.Menu:=⟨6809020421969280636,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m18:MaskCensus.Menu:=⟨2097152,[21],by decide +kernel⟩
def m19:MaskCensus.Menu:=⟨262144,[18],by decide +kernel⟩
def m20:MaskCensus.Menu:=⟨6809020417674313316,[2,5,6,9,10,11,12,13,14,15,16,17,19,20,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m21:MaskCensus.Menu:=⟨6809020421971377788,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m22:MaskCensus.Menu:=⟨6809020417676410468,[2,5,6,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m23:MaskCensus.Menu:=⟨6809020147093732988,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m24:MaskCensus.Menu:=⟨274877906944,[38],by decide +kernel⟩
def m25:MaskCensus.Menu:=⟨6809020142798765668,[2,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m26:MaskCensus.Menu:=⟨6806768622157954684,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m27:MaskCensus.Menu:=⟨2251799813685248,[51],by decide +kernel⟩
def m28:MaskCensus.Menu:=⟨6806768617862987364,[2,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m29:MaskCensus.Menu:=⟨6804516822344269436,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,53,54,57,58,59,60,62],by decide +kernel⟩
def m30:MaskCensus.Menu:=⟨4503599627370496,[52],by decide +kernel⟩
def m31:MaskCensus.Menu:=⟨6804516818049302116,[2,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,53,54,57,58,59,60,62],by decide +kernel⟩
def m32:MaskCensus.Menu:=⟨6809020421971639932,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m33:MaskCensus.Menu:=⟨6802264747652415100,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,39,40,41,42,43,44,45,46,49,50,53,54,57,58,59,60,62],by decide +kernel⟩
def m34:MaskCensus.Menu:=⟨6809020417676672612,[2,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m35:MaskCensus.Menu:=⟨6809019874363309692,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m36:MaskCensus.Menu:=⟨549755813888,[39],by decide +kernel⟩
def m37:MaskCensus.Menu:=⟨6809020424119123580,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m38:MaskCensus.Menu:=⟨6809019872215826044,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m39:MaskCensus.Menu:=⟨9114862883576938108,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m40:MaskCensus.Menu:=⟨6809019874363244156,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m41:MaskCensus.Menu:=⟨65536,[16],by decide +kernel⟩
def m42:MaskCensus.Menu:=⟨9114863433332751996,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m43:MaskCensus.Menu:=⟨6809020424119058044,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m44:MaskCensus.Menu:=⟨9114863433332817532,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m45:MaskCensus.Menu:=⟨9006777042275925628,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m46:MaskCensus.Menu:=⟨144115188075855872,[57],by decide +kernel⟩
def m47:MaskCensus.Menu:=⟨9150892230351781500,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
def m48:MaskCensus.Menu:=⟨8970748245256961660,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m49:MaskCensus.Menu:=⟨9114863433332817468,[2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m50:MaskCensus.Menu:=⟨64,[6],by decide +kernel⟩
def m51:MaskCensus.Menu:=⟨8826633057181105722,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m52:MaskCensus.Menu:=⟨4,[2],by decide +kernel⟩
def m53:MaskCensus.Menu:=⟨288230376151711744,[58],by decide +kernel⟩
def m54:MaskCensus.Menu:=⟨9114862333821189690,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m55:MaskCensus.Menu:=⟨1099511627776,[40],by decide +kernel⟩
def m56:MaskCensus.Menu:=⟨9114863433332751930,[1,3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m57:MaskCensus.Menu:=⟨9114863433332817466,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m58:MaskCensus.Menu:=⟨8826631957669412408,[3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m59:MaskCensus.Menu:=⟨8826631957669477942,[1,2,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m60:MaskCensus.Menu:=⟨8826631957669477938,[1,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m61:MaskCensus.Menu:=⟨8826631957652700734,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m62:MaskCensus.Menu:=⟨16777216,[24],by decide +kernel⟩
def m63:MaskCensus.Menu:=⟨8826631957652700730,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m64:MaskCensus.Menu:=⟨8826631957669477926,[1,2,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m65:MaskCensus.Menu:=⟨8826631957669477922,[1,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m66:MaskCensus.Menu:=⟨8826631957652700710,[1,2,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m67:MaskCensus.Menu:=⟨8826631957665283646,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m68:MaskCensus.Menu:=⟨8826631957648506422,[1,2,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m69:MaskCensus.Menu:=⟨4194304,[22],by decide +kernel⟩
def m70:MaskCensus.Menu:=⟨8826631957665283642,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m71:MaskCensus.Menu:=⟨8826631957665283638,[1,2,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m72:MaskCensus.Menu:=⟨8826631957669477934,[1,2,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m73:MaskCensus.Menu:=⟨8826631957665283630,[1,2,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m74:MaskCensus.Menu:=⟨8826631957669477930,[1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m75:MaskCensus.Menu:=⟨8826631957669477950,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m76:MaskCensus.Menu:=⟨8826631957669477946,[1,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,59,60,61,62],by decide +kernel⟩
def m77:MaskCensus.Menu:=⟨9114862333821189694,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m78:MaskCensus.Menu:=⟨9114863433324363326,[1,2,3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m79:MaskCensus.Menu:=⟨9114863433324363322,[1,3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m80:MaskCensus.Menu:=⟨8388608,[23],by decide +kernel⟩
def m81:MaskCensus.Menu:=⟨9114863433332751934,[1,2,3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m82:MaskCensus.Menu:=⟨9114863433332817470,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m83:MaskCensus.Menu:=⟨9114862333821124152,[3,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m84:MaskCensus.Menu:=⟨9150892230351781438,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
def m85:MaskCensus.Menu:=⟨9006777042275925630,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m86:MaskCensus.Menu:=⟨4539206211924393534,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m87:MaskCensus.Menu:=⟨4611686018427387904,[62],by decide +kernel⟩
def m88:MaskCensus.Menu:=⟨4539206211924360830,[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m89:MaskCensus.Menu:=⟨32768,[15],by decide +kernel⟩
def m90:MaskCensus.Menu:=⟨4539206211924393598,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m91:MaskCensus.Menu:=⟨4539206211924360766,[1,2,3,4,5,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m92:MaskCensus.Menu:=⟨9150892230351781502,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
def m93:MaskCensus.Menu:=⟨4395091023848537660,[2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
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
namespace OriginalBoard8.Tariffs.ActualChart04a326afaf
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,57,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[381440,377344,379392,381440,379392,378368,377344,381440],#[(-381440),(-379392),(-377344),(-375296),(-374272),(-375296),(-376320),(-377344)],#[(-2048),0,2048,4096,169984,2048,0,2048]],(-18),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[0,0,2048,0,0,2048,0,0],#[0,0,(-2048),0,0,(-2048),0,0],#[0,0,2048,2048,11605,2048,2048,0]],(-28),0,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[19117,13655,8193,2731,(-2731),(-8193),(-13655),(-19117)]),(-30),12289,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),10240,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[12288,(-43008),24576,(-18432),(-18432),0,6144,0],#[(-628907),(-610475),(-604331),(-604331),(-337408),59904,(-585899),(-28843)]],(-12),(-622763),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-215040),(-147456),(-92160),(-18432),(-18432),0,6144,12288],#[(-221184),(-153600),209579,199339,(-24576),(-6144),0,6144]],(-26),12288,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-119979),(-100864),(-54443),(-46251),(-27136),(-18944),171,8363],#[0,19115,27307,73728,163157,101035,120149,128341],#[(-19115),0,8192,49152,73728,81920,101035,109227]],(-28),117589,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-16384),(-24576),(-32768),(-40960),(-49152),(-94208),(-102400),(-110592)],#[16384,8192,0,(-8192),(-16384),(-61440),(-69632),(-77824)],#[(-55296),(-63488),(-71680),0,(-104448),(-133120),(-141312),(-149504)]],(-14),(-149504),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[701952,701952,701952,701952,701952,701952,701952,701952],#[560640,560640,560640,560640,560640,560640,560640,620032],#[0,0,0,0,0,0,0,0]],(-21),1266688,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,268288],#[0,(-59392),(-59392),(-59392),(-59392),(-59392),(-59392),(-59392)],#[18432,0,0,18432,18432,0,0,18432]],(-21),(-55296),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-78848),(-56320),(-44032),1024,0,(-44032),(-68608),(-105472)],#[0,12288,34816,47104,47104,34816,10240,(-26624)]],(-7),(-30208),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-36864),0,24576,73728,73728,24576,12288,(-12288)],#[(-898560),(-893781),(-869205),(-766805),(-856917),(-869205),(-893781),(-906069)]],(-21),(-867669),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,0,12288,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-338432),(-338432),(-338432),(-338432),(-338432),(-338432),(-338432),(-338432)],#[471552,449024,449024,461312,449024,449024,449024,449024],#[(-2731),2731,(-2731),(-2731),(-2731),(-2731),0,(-2731)]],(-21),112469,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-4096),10923,43691,108544,60075,77824,32768,0],#[0,49152,81920,98304,288768,81920,49152,38229]],(-21),100352,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-32768),16384,49152,108544,108544,49152,32768,0],#[12288,0,32768,49152,262827,129707,0,(-16384)]],(-21),51200,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[17749,51200,75776,77824,77824,163157,0,21845],#[(-49152),0,24576,112640,46421,21845,(-27307),(-29355)]],(-19),49493,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-145408),(-71680),0,2048,2048,0,(-24576),(-53931)],#[13653,0,49152,159744,73728,49152,19797,17749]],(-21),22869,2^60⟩),(⟨EasternCensus.owner75,false,#[#[10240,0,10240,0,0,10240,7509,10240],#[0,2731,0,10240,10240,0,10240,0]],(-14),10240,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),0,(-10240),(-10240),0,(-5461),0],#[(-5461),0,(-5461),4779,4779,(-5461),4779,(-5461)]],(-14),(-5461),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[286720,0,(-22528),(-30720),(-30720),(-22528),0,(-22528)],#[83968,0,22528,30720,30720,22528,0,83968]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-519680),(-497152),(-519680),(-527872),(-527872),(-519680),(-497152),(-210432)],#[474624,497152,536064,527872,527872,536064,497152,581120]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[452096,431616,444587,450731,430251,444587,431616,452096],#[0,20480,7509,38229,1365,7509,20480,0]],(-14),452096,2^60⟩,⟨EasternCensus.owner77,true,#[#[7509,(-12971),0,6144,6144,0,(-12971),7509],#[(-38229),(-17749),(-30720),0,0,(-30720),(-17749),(-38229)]],(-14),(-30720),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[2048,(-12288),0,(-12288),(-12288),0,(-10240),2048],#[0,12288,2048,14336,14336,2048,14336,2048]],(-14),2048,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-2048),3413,(-2048),(-14336),(-14336),(-2048),2731,0],#[(-172544),(-175275),(-170496),(-158208),(-158208),(-170496),(-175957),(-170496)]],(-14),(-172544),2^60⟩),(⟨EasternCensus.owner81,false,#[#[914944,925184,896512,867840,867840,896512,925184,1132032],#[(-47104),(-57344),(-28672),0,0,(-16384),(-57344),(-47104)]],(-14),867840,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-217088),(-206848),(-235520),(-264192),(-264192),(-235520),(-206848),0],#[458240,448000,488960,505344,505344,488960,448000,458240]],(-14),241152,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[(-214528),(-396800),(-427520),(-458240),(-458240),(-427520),(-396800),(-382464)],#[382464,396800,427520,458240,458240,427520,396800,382464]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[51200,36864,6144,(-24576),(-24576),6144,36864,219136],#[(-51200),(-36864),(-6144),24576,24576,0,(-36864),(-51200)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[79189,65536,49152,32768,(-16384),0,(-16384),(-6827)],#[0,9557,(-6827),9557,(-6827),(-55979),(-72363),(-86016)]],(-14),(-6827),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-51883),(-56661),(-49152),14336,16384,0,9557,25941],#[(-474965),(-458581),(-449024),(-465408),(-365056),(-399872),(-392363),(-397141)]],(-14),(-449024),2^60⟩)))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,36693,28501,23040,23040,25771,17579,0,0,28501,135680,221696,221696,17579,25771,229888,28501,135680,44885,512512,512512,9387,23040,41472,23040,221696,512512,762368,762368,512512,221696,23040,23040,221696,512512,762368,762368,512512,221696,23040,31232,135680,23040,512512,512512,47616,135680,0,0,28501,21675,221696,221696,39424,41472,202581,0,0,29867,23040,23040,41472,49664,0],#[0,(-548181),(-528384),(-456704),(-456704),(-528384),(-535211),0,0,(-451243),(-172032),(-529749),0,(-172032),(-527019),(-507904),(-529749),(-537941),(-546133),(-554325),462848,225280,(-172032),(-529749),(-456704),0,462848,0,798720,462848,0,(-456704),(-456704),0,462848,798720,798720,462848,0,(-456704),(-529749),(-172032),(-507904),462848,462848,(-543403),(-535211),0,0,(-524288),(-516096),0,0,(-535211),(-527019),(-535211),0,0,(-524288),(-456704),(-456704),(-527019),(-535211),0],0,0,(-498518)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,3413,18432,(-52565),0,(-89429),(-107861),0,0,5461,(-15701),(-70997),186368,(-107861),(-89429),(-73728),5461,104448,(-34133),468992,(-181589),(-92160),(-36864),(-18432),0,(-25941),(-81237),714752,714752,468992,(-18432),0,0,(-44373),468992,(-55296),714752,468992,186368,0,18432,(-12971),321536,468992,(-18432),321536,104448,0,0,5461,0,186368,186368,0,18432,0,0,0,22528,0,0,22528,36864,0],#[0,(-202752),(-184320),(-165888),0,(-184320),(-189781),0,0,(-184320),398677,0,(-184320),398677,(-171349),(-189781),(-184320),400725,877909,1066325,1146880,877909,398677,(-158379),0,611669,1154389,1441109,1521664,1154389,609621,7509,(-165888),445781,988501,1275221,1355776,988501,(-103083),(-158379),(-110592),400725,(-2731),1066325,1146880,(-58027),398677,0,0,(-76459),400725,(-2731),604160,400725,(-168619),(-189781),0,0,(-76459),(-58027),(-76459),(-131755),(-169301),0],0,0,(-165888)⟩
def bank28:Tariff:=.one ⟨#[55],7,(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,857600,183296,522925,391168,604160,164864,3118080,155648,674816,857600,857599,857600,857600,(-159744),1429504,986453,578560,(-404992),4887552,857600,591872,808960,857600,857600,6974464,(-198144),1427458,460800,857600,578560,6773760,32768,857600,443392,2014552,32768,5152768,32768,992939,915456,857600,32768,7275520,183296,1116160,443392,857600,32768,857601,527360,4963328,499030,857600,32768,8881152,32768,857600,1630549,857602],#[0,2855595,1941504,1546240,1546240,1941504,2870613,0,0,1551701,897024,602112,602112,897024,1548971,2895872,1941504,897024,360448,131072,131072,360448,897024,1945600,1546240,602112,131072,0,0,131072,602112,1546240,1546240,602112,131072,0,0,131072,602112,1546240,1941504,897024,360448,131072,131072,360448,897024,0,0,1551701,897024,602112,602112,897024,1564672,2868565,0,0,1945600,1546240,1546240,1945600,2868565,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank24,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank27,bank28,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank30,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[]⟩
def freeChairs : ℕ := 9006777042275925630
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-5462)⟩,⟨1,1,4096⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m85,m85,m85,m85,m85,m85,m85,m85,m85,m85,m85,m2,m85,m85,m85,m85,m85,m85,m85,m85,m85,m85,m85,m4,m85,m85,m85,m85,m85,m5,m85,m85,m85,m85,m85,m7,m85,m85,m85,m85,m85,m9,m85,m85,m85,m85,m85,m10,m85,m85,m85,m85,m85,m85,m85,m46,m85,m85,m85,m12,m85,m85,m85,m85]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[0,(-4096),(-2048),0,(-2048),(-3072),(-4096),(-2048),0,2048,3072,2048,1024,0,4096]) (.tiny #[0,0,(-2048),(-2048),0,(-2048),(-2048),0,(-2048),(-2048),0,(-2048),(-2048),0,0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-5462) #[0,19117,38234,57351,76468,95585]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344),(-71680)]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-119979),(-100864),(-92672),(-73557),(-27136),(-18944),170,8362,27477,35670,82090,101205,109397,128512,136704]) (.tiny #[0,(-8192),(-16384),(-24576),(-32768),(-77824),(-86016),(-94208),(-102400),(-110592),(-155648),(-163840),(-172032),(-180224),(-188416)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,701952,1262592,1262592]) (.straight 1 0 #[0,0,(-59392),(-59392)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,(-338432),110592,107861]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart04a326afaf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc3a2cdc958
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,6,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-62),0,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-60),(-3072),2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-614),(-8192),(-4096),0,0,(-10240),(-8192),(-614)],#[614,4710,8806,12902,14950,16998,6758,8806],#[(-8192),(-2048),4096,136192,4096,2048,(-4096),0]],(-18),(-5530),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-125918),(-126532),(-124484),(-126532),(-125303),(-122436),(-125303),(-125918)],#[(-614),(-1229),(-3277),44237,0,(-2048),0,(-614)],#[25395,0,2048,1434,1229,3277,2662,614]],(-28),(-125918),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-30),0,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-18),10240,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[1435,1025,615,205,(-205),(-615),(-1025),(-1435)]),(-35),2766,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-5733),(-4095),(-2457),(-819),819,2457,4095,5733]),(-49),6450,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[(-454656),(-453632),(-449536),(-453632),(-452608),(-420454),(-452608),(-454656)],#[454656,(-335667),(-334643),114688,0,(-333619),(-332595),(-339763)],#[(-804830),(-806878),(-810974),(-786398),(-805854),(-809950),(-805854),(-804830)]],(-28),(-1599249),2^60⟩,⟨EasternCensus.owner58,true,#[#[198690,202786,208930,200738,200738,188450,180258,176162],#[(-558046),(-553950),(-570334),(-511147),(-582622),(-590814),(-576478),(-580574)],#[22528,18432,20480,24576,20480,16384,4096,0]],(-16),(-367548),2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-299998),(-422878),(-392158),(-361438),(-330718),(-312286),(-306142),(-312286)],#[(-30720),0,30720,61440,268288,288768,79872,549274]],(-12),(-336862),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-129024),(-20480),(-104448),(-61440),(-30720),(-12288),(-6144),0],#[(-12288),(-6144),0,120832,180224,184320,98304,116736]],(-16),(-6144),2^60⟩)),((⟨EasternCensus.owner67,false,#[#[(-470801),(-484318),(-489643),(-497835),(-497835),(-489643),(-481451),(-470801)],#[(-16384),(-8192),0,72090,72499,0,(-614),(-13517)]],(-14),(-489643),2^60⟩,⟨EasternCensus.owner67,true,#[#[5325,(-2867),(-9421),(-13517),(-13517),(-5325),0,13517],#[(-83968),(-75776),(-70451),12698,11059,(-66355),0,(-81101)]],(-14),(-75776),2^60⟩),(⟨EasternCensus.owner68,false,#[#[32768,57344,65536,118784,98304,106496,131072,139264],#[(-32768),(-8192),0,24576,32768,40960,65536,73728],#[(-57344),(-32768),(-24576),0,8192,16384,40960,49152]],(-28),155648,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-679902),(-688094),(-711031),(-700382),(-742161),(-731511),(-776567),(-799505)],#[88474,80282,57344,67994,75571,0,10650,(-31130)],#[88474,80282,57344,49152,24576,0,(-8192),(-31130)]],(-14),(-622558),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,6144,6144,0,0,0],#[0,0,0,0,0,0,0,21094]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[198076,198076,198076,198076,198076,198076,210364,198076],#[55910,0,0,0,6144,0,0,55910],#[21094,0,0,0,0,0,0,21094]],(-21),202172,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-76390),(-64102),(-47514),0,(-35226),(-47514),(-72090),(-108954)],#[(-1551940),(-1535351),(-1523063),(-1510775),(-1510775),(-1523063),(-1547639),(-1584503)]],(-7),(-1585630),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-116326),(-79462),(-54886),(-42598),0,(-54886),(-79462),(-91750)],#[0,36864,61440,73728,73728,61440,49152,24576]],(-21),(-16486),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[170428,170428,170428,170428,170428,170428,170428,170428],#[(-23518),(-23518),(-23518),(-23518),(-23518),(-23518),(-23518),13961],#[(-151518),(-151518),(-151518),(-151518),(-151518),(-151518),(-148036),(-151518)]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,(-37478),(-37478),(-37478),(-37478),(-37478),(-37478),(-37478)],#[0,0,0,0,0,0,0,0]],(-21),(-32870),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-28672),0,24576,24576,24576,0,(-24576),(-28672)],#[(-49152),0,24576,120627,121037,(-4096),(-28672),(-28672)]],(-19),(-1024),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-657374),(-657374),(-608222),(-583646),(-583646),(-593886),(-618462),(-643038)],#[(-1275870),(-1290820),(-1241668),(-1217092),(-1120631),(-1241668),(-1266244),(-1276484)]],(-21),(-1857058),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-190020),(-200260),(-190020),(-200260),(-200260),(-170155),(-200260),(-190020)],#[(-10240),0,(-10240),0,0,(-10240),0,(-10240)]],(-14),(-200260),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-28058),(-30106),(-28058),(-38298),(-38298),0,(-30106),(-28058)],#[(-2048),0,(-2048),16384,8192,(-2048),0,(-2048)]],(-14),(-30106),2^60⟩),(⟨EasternCensus.owner76,false,#[#[563234,540706,512034,514082,514082,512034,534562,817801],#[(-22528),0,22528,20480,20480,22528,0,(-28672)]],(-14),534562,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-305766),(-283238),(-305766),(-303718),(-303718),(-305766),(-283238),0],#[84002,3516,26044,23996,23996,26044,3516,84002]],(-14),(-279722),2^60⟩)),((⟨EasternCensus.owner77,false,#[#[(-57924),(-78404),(-97860),(-118340),(-119364),(-98884),(-78404),(-57924)],#[(-40960),(-20480),0,20480,39936,(-1024),(-20480),(-40960)]],(-14),(-98884),2^60⟩,⟨EasternCensus.owner77,true,#[#[69222,10240,(-10240),8806,8806,0,20480,69222],#[(-22528),(-2048),18432,55296,59392,28672,8192,0]],(-14),18432,2^60⟩),(⟨EasternCensus.owner78,false,#[#[12288,0,12288,0,0,12288,8192,12288],#[0,4096,0,14336,12288,0,12288,0]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[12288,0,12288,0,0,40346,0,12288],#[(-20480),(-8192),(-20480),2048,0,(-20480),(-8192),(-20480)]],(-14),(-8192),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[18432,0,(-18432),(-73728),(-36045),(-17613),2867,21299],#[(-76595),(-56115),(-37683),0,132506,0,(-55296),(-73728)]],(-14),(-55296),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-434142),(-452574),(-507870),(-526302),(-479403),(-482270),(-463838),(-428203)],#[0,18432,36864,62464,204800,62464,181862,(-11264)]],(-14),(-445406),2^60⟩),(⟨EasternCensus.owner81,false,#[#[0,6758,(-21914),(-50586),(-50586),(-21914),6758,35430],#[(-35430),(-6758),21914,50586,50586,28058,(-6758),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[411068,207701,179029,150357,150357,179029,207701,411068],#[(-28672),0,28672,57344,57344,28672,0,6758]],(-14),207701,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[79258,61440,30720,0,0,30720,61440,240230],#[(-79258),(-61440),(-30720),0,0,(-30720),(-61440),(-79258)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-17818),(-48538),(-79258),(-79258),(-48538),(-17818),0],#[(-100318),(-82500),(-51780),(-21060),(-21060),(-51780),(-82500),(-100318)]],(-14),(-100318),2^60⟩),(⟨EasternCensus.owner83,false,#[#[30310,16384,0,(-16384),(-32768),(-37478),(-51405),(-67789)],#[98099,81715,67789,63078,46694,30310,13926,0]],(-14),30310,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-104653),(-88269),(-71885),(-32768),(-16384),0,16384,32768],#[0,16384,32768,49152,139264,104653,121037,137421]],(-14),32768,2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-14),(-2)⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],7,5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254976,155648,353724,183296,505241,400793,353723,164864,3118080,155648,363963,353723,353723,353724,1174120,353724,353723,353723,353723,353724,4887552,353723,619929,353725,1441177,353723,6974464,205414,1389571,466943,362496,582041,6773760,32768,353724,449535,4849664,32768,5152768,32768,996761,1372571,353724,32768,7275520,183296,353723,449535,1018265,32768,353726,530841,4963328,353723,460186,32768,8881152,32768,353724,353726,1537433],#[0,2873959,1927783,1542759,1542759,1933927,0,0,0,1545831,890881,602112,602112,890881,1542759,2885220,1923687,890881,360448,131072,131072,360448,892109,1938023,1542759,602112,131072,0,0,131072,602112,1542759,1542759,602112,131072,0,0,131072,602112,1542759,1923687,890881,360448,131072,131072,360448,890881,0,0,1546855,890881,602112,602112,890881,1550951,2869654,0,2851841,1927783,1542759,1542759,1942324,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank28,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,9,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924393534
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,0⟩,⟨1,1,2048⟩),(8,⟨1,1,0⟩,⟨1,1,(-2048)⟩),(9,⟨1,1,(-410)⟩,⟨1,1,1638⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m86,m86,m86,m86,m86,m86,m86,m86,m86,m86,m86,m2,m86,m86,m86,m86,m86,m86,m86,m86,m86,m86,m86,m4,m86,m86,m86,m86,m86,m5,m86,m86,m86,m86,m86,m7,m86,m86,m86,m50,m86,m9,m86,m86,m86,m86,m86,m10,m86,m86,m86,m86,m86,m86,m86,m87,m86,m86,m86,m12,m86,m86,m86,m86]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[0,(-7578),(-3482),614,614,(-9626),(-7578),(-3482),614,4710,6758,(-3482),(-1434),614,8192]) (.tiny #[(-126532),(-127147),(-129195),(-129809),(-127761),(-129809),(-128580),(-126532),(-128580),(-129195),(-127146),(-127351),(-127966),(-125918),(-126532)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 0 #[0,0,0,0,0]) (.straight 1 (-2048) #[0,7168,14336,21504,28672]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 (-410) #[0,1435,2870,4305,5740,7175,8610]) (.straight 1 1638 #[0,(-5733),(-11466),(-17199),(-22932),(-28665),(-34398)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-790323),(-789299),(-788275),(-789299),(-788275),(-787251),(-794419),(-793395),(-789299),(-793395),(-792371),(-788275),(-792371),(-794419)]) (.tiny #[(-359356),(-355260),(-371644),(-367548),(-383932),(-392124),(-388028),(-381884),(-390076),(-394172),(-402364),(-410556),(-414652),(-400316),(-404412)]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,24576,32768,57344,65536,73728,98304,106496,131072,139264,147456,172032,180224,204800,212992]) (.tiny #[(-591428),(-599620),(-622558),(-630750),(-653687),(-679902),(-688094),(-711032),(-719224),(-742161),(-731512),(-776567),(-799505),(-807697),(-830635)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,198076,198076,198076]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,170428,146910,(-4608)]) (.straight 1 0 #[0,0,(-37478),(-37478)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137609+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartc3a2cdc958
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad173bf561
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-60),0,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-5243),(-3745),(-2247),(-749),749,2247,3745,5243]),(-58),(-3745),2^60⟩),(⟨EasternCensus.owner34,false,#[#[6144,8192,10240,12288,10923,9557,8192,10240],#[(-6144),(-4096),(-2048),0,(-1365),(-2731),(-4096),(-2048)],#[(-8192),(-6144),0,108894,2048,0,(-6144),(-4096)]],(-18),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[3197,(-2048),0,0,0,0,(-2048),0],#[(-3197),(-1149),(-3197),41160,41160,(-3197),(-1149),(-3197)],#[(-878186),(-876138),(-874090),(-701259),(-878186),(-876138),(-876138),(-878186)]],(-28),(-881383),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),0,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[19579,13985,8391,2797,(-2797),(-8391),(-13985),(-19579)]),(-16),32066,2^60⟩),(⟨EasternCensus.owner58,false,#[#[2647,5295,3971,4633,5295,7942,6743,2647],#[(-2647),(-1986),(-1324),(-662),0,662,1324,(-4633)],#[1199,0,2647,41809,3971,2647,5295,1199]],(-26),3308,2^60⟩,⟨EasternCensus.owner58,true,#[#[348591,348940,357982,351238,351238,355334,351238,348591],#[(-348591),(-348591),(-355334),(-346293),(-345943),(-353036),(-348940),(-348591)],#[(-158964),(-154868),(-154518),(-152220),(-106964),(-152220),(-156316),(-158964)]],(-14),(-158964),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner65,false,#[#[0,(-49152),(-30720),(-24576),(-18432),0,6144,0],#[(-518687),(-500255),(-494111),(-487967),(-225573),(-199199),(-469535),(-487967)]],(-12),(-512543),2^60⟩,⟨EasternCensus.owner65,true,#[#[295518,246366,310553,277086,264798,283230,289374,295518],#[0,6144,12288,128874,188816,30720,49152,55296]],(-16),301662,2^60⟩),(⟨EasternCensus.owner67,false,#[#[135824,116892,115094,106902,106902,115094,125284,135824],#[(-504426),(-411467),(-486044),(-405922),(-477852),(-486044),(-487842),(-496034)]],(-14),(-370950),2^60⟩,⟨EasternCensus.owner67,true,#[#[8192,0,(-8192),(-16384),(-12338),1049,9241,16584],#[(-8192),(-9241),4146,12338,81920,8192,0,(-8192)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-32768),(-8192),0,71930,76026,73728,98304,106496],#[32768,57344,65536,106496,131072,139264,163840,172032],#[(-24576),0,8192,49152,143360,81920,106496,114688]],(-28),253952,2^60⟩,⟨EasternCensus.owner68,true,#[#[16384,8192,0,(-8192),(-16384),(-24576),(-49152),(-57344)],#[(-16384),(-24576),(-32768),(-40960),2597,(-73728),(-81920),(-90112)],#[57344,49152,40960,32768,24576,0,(-8192),(-16384)]],(-14),(-16384),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-596449),(-596449),(-596449),(-596449),(-596449),(-596449),(-596449),(-596449)],#[596449,596449,596449,596449,596449,596449,596449,596449],#[23677,0,0,0,0,0,0,23677]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[1412034,1412034,1399746,1399746,1399746,1399746,1412034,1399746],#[64637,0,0,0,6144,0,0,64637],#[23677,0,0,0,0,0,0,23677]],(-21),1403842,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-59842),(-36864),(-12288),0,0,(-12288),(-36864),(-63938)],#[4096,28672,51650,63938,189215,51650,27074,0]],(-7),5632,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-24576),12288,36864,49152,49152,36864,24576,0],#[(-61440),(-24576),0,12288,199555,0,(-24576),(-36864)]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,18432,18432,0,0,0],#[0,0,0,0,0,0,899,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[544225,544225,544225,544225,544225,544225,544225,565854],#[0,899,0,0,0,0,899,0]],(-21),548833,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-62839),(-28522),(-3946),0,0,(-24576),(-12738),(-60541)],#[(-559248),(-510096),(-485520),(-402700),(-402700),(-416387),(-546060),(-542114)]],(-19),(-542989),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-15154),10021,31451,56027,56027,51231,26655,(-4514)],#[(-226329),(-152601),(-103449),0,(-78873),(-103449),(-134619),(-139414)]],(-21),(-80316),2^60⟩),(⟨EasternCensus.owner75,false,#[#[389726,379486,389726,379486,379486,402313,379486,389726],#[0,10240,0,10240,10240,0,10240,0]],(-14),389726,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-4146),0,(-10240),(-10240),0,2647,0],#[0,(-2647),0,16234,14736,0,4146,0]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-263293),(-285821),(-308349),(-306301),(-306301),(-308349),(-285821),0],#[(-43008),(-20480),2048,0,0,2048,(-20480),(-43008)]],(-14),(-306301),2^60⟩,⟨EasternCensus.owner76,true,#[#[1119838,1142366,1119838,1121886,1121886,1119838,1142366,1164894],#[(-45056),(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),1119838,2^60⟩),(⟨EasternCensus.owner77,false,#[#[547297,526817,506337,485857,517726,506337,526817,547297],#[(-40960),(-20480),0,0,37838,0,(-20480),(-40960)]],(-14),506337,2^60⟩,⟨EasternCensus.owner77,true,#[#[40960,20480,0,11389,11389,0,20480,40960],#[(-40960),(-20480),0,33867,(-11389),0,21329,(-40960)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-4146),8142,(-4146),(-4146),8142,(-4146),0],#[(-4146),0,(-12288),0,0,(-12288),0,(-4146)]],(-14),(-4146),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-8142),(-12288),0,(-12288),(-12288),25525,(-5495),(-8142)],#[8142,5495,0,12288,16784,0,12288,8142]],(-14),0,2^60⟩),(⟨EasternCensus.owner79,false,#[#[18432,0,(-18432),(-22528),(-76026),(-57594),(-2298),16134],#[(-92160),(-36864),(-18432),0,(-18432),(-57594),(-76026),(-94458)]],(-14),(-76026),2^60⟩,⟨EasternCensus.owner79,true,#[#[171614,153182,143641,125209,114869,133301,151733,133301],#[19881,1449,19881,38313,27973,9541,0,(-18432)]],(-14),153182,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[215290,9341,(-19331),(-41859),(-41859),(-9091),9341,0],#[0,(-9341),19331,41859,41859,19331,(-9341),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-516827),(-507486),(-536158),(-558686),(-558686),(-536158),(-507486),(-516827)],#[516827,507486,536158,558686,558686,536158,507486,516827]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[750948,735713,704993,674273,674273,704993,735713,750948],#[0,15235,45955,76675,76675,45955,15235,0]],(-14),750948,2^60⟩,⟨EasternCensus.owner82,true,#[#[76675,61440,30720,0,0,30720,61440,76675],#[430811,446046,476766,507486,507486,476766,446046,430811]],(-14),507486,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[110192,102200,85816,89912,89912,24376,7992,0],#[24376,16384,0,24576,(-65536),(-61440),(-77824),(-85816)]],(-14),24376,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-16384),0,10989,92210,52748,69132,80122,96506],#[(-85516),(-69132),(-58143),(-41759),35365,0,10989,27373]],(-14),10989,2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],7,5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253601,155648,492544,183296,519043,397312,958945,164864,3118080,155648,958947,958946,1016957,958945,1269387,178688,958946,958946,958945,958945,4887552,958945,592771,958945,983523,(-352737),6974464,958945,1532854,466944,958945,579459,6773760,32768,958945,449536,4849664,32768,5152768,32768,1004544,958946,307200,32768,7275520,183296,958945,449536,1028048,32768,958946,528259,4963328,502659,958945,32768,8881152,32768,958945,958946,1394289],#[0,2857309,1935160,1545341,1545341,1939655,2855860,0,0,1549437,890880,602112,602112,890880,1547988,0,1932163,890880,360448,131072,131072,360448,890880,1949944,1545341,602112,131072,0,0,131072,602112,1545341,1545341,602112,131072,0,0,131072,602112,1545341,1932163,890880,360448,131072,131072,360448,890880,0,0,1547139,890880,602112,602112,890880,1563771,2864252,0,2855011,1935160,1545341,1545341,1941952,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank28,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank30,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924360830
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,0⟩,⟨1,1,1498⟩),(8,⟨1,1,(-4096)⟩,⟨1,1,(-5594)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m88,m88,m88,m88,m88,m88,m88,m88,m88,m88,m88,m2,m88,m88,m88,m88,m88,m88,m88,m88,m88,m88,m88,m4,m88,m88,m88,m88,m88,m5,m88,m88,m88,m88,m88,m7,m88,m88,m88,m89,m88,m9,m88,m88,m88,m88,m88,m10,m88,m88,m88,m88,m88,m88,m88,m87,m88,m88,m88,m12,m88,m88,m88,m88]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 1498 #[0,(-5243),(-10486),(-15729),(-20972),(-26215),(-31458),(-36701),(-41944),(-47187)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[0,2048,4096,6144,4779,3413,2048,4096,6144,8192,6826,5461,4096,6144,8192]) (.tiny #[0,(-5245),(-3197),(-5245),(-3197),(-3197),(-5245),(-3197),(-5245),(-3197),(-3197),(-5245),(-3197),(-5245),(-3197)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-4096) #[0,14336,28672,43008,57344]) (.straight 1 (-5594) #[0,19579,39158,58737,78316]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[0,661,1323,1985,2647,3309,3971,(-1986),661,(-662),0,662,3309,2110,(-1986)]) (.tiny #[0,0,(-6743),(-6394),2647,(-4445),(-4096),0,(-4096),(-6743),2298,(-1798),(-4445),(-349),0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[0,24576,32768,57344,65536,106496,131072,139264,163840,172032,212992,237568,245760,270336,278528]) (.tiny #[0,(-8192),(-16384),(-24576),(-32768),(-57344),(-65536),(-73728),(-81920),(-90112),(-98304),(-122880),(-131072),(-139264),(-147456)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-596449),0,0]) (.straight 1 0 #[0,1399746,1399746,1399746]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,0,544225,544225]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartad173bf561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0b5812a823
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[(-90453),(-88405),(-84309),(-78165),(-78165),(-84309),(-82261),(-78165)],#[(-973824),(-967680),(-963584),(-961536),(-933547),(-945542),(-961536),(-957440)],#[(-6144),0,6144,8192,8192,8192,6144,10971]],(-18),(-1049941),2^60⟩,⟨EasternCensus.owner34,true,#[#[1365,2048,0,1365,(-683),0,683,1365],#[(-1365),0,0,38912,1365,0,683,(-1365)],#[0,683,1365,2048,0,82920,(-683),0]],(-28),(-1),2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[41986,29990,17994,5998,(-5998),(-17994),(-29990),(-41986)]),(-30),22090,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[4606,3290,1974,658,(-658),(-1974),(-3290),(-4606)]),(-30),3290,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[18432,12288,47787,(-18432),0,18432,24576,18432],#[(-575122),(-556690),(-538258),(-532114),(-279479),(-556690),(-568978),0]],(-12),(-550546),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-50469),(-19749),43739,4827,4827,0,6144,23259],#[(-510025),(-492910),(-486766),(-374126),(-485449),(-485449),(-454729),(-436297)]],(-16),(-480622),2^60⟩),(⟨EasternCensus.owner67,false,#[#[17115,731,0,(-8192),(-8192),0,8192,17115],#[(-1064594),(-1056402),(-1048210),(-1040018),(-964608),(-1048210),(-1035971),(-1057134)]],(-14),(-1048211),2^60⟩,⟨EasternCensus.owner67,true,#[#[17115,8192,0,(-8192),(-8192),0,8192,17115],#[(-8192),0,8192,16384,84334,8192,0,(-8192)]],(-14),8192,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[794990,819566,805376,829952,846043,862427,887003,903095],#[(-1041481),(-1016905),(-1000521),(-976238),(-959854),(-943762),(-919186),(-903095)],#[0,24576,40960,65243,81627,97719,122295,138386]],(-28),(-7900),2^60⟩,⟨EasternCensus.owner68,true,#[#[15799,7607,(-585),(-8777),0,(-25161),(-33353),(-41545)],#[40960,32768,24576,16384,8192,0,(-8192),(-16384)],#[(-37595),(-45787),(-53979),15067,0,(-78555),(-86747),(-94939)]],(-14),(-38180),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-43691),(-43691),(-43691),(-43691),(-43691),(-43691),(-43691),(-43691)],#[102400,39595,39595,39595,39595,39595,39595,39595],#[21845,0,0,21845,21845,0,0,21845]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[62805,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),4096,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[16384,40960,53248,65536,65536,53248,28672,0],#[24576,36864,61440,247491,73728,61440,36864,0]],(-7),91648,2^60⟩,⟨EasternCensus.owner71,true,#[#[0,81920,61440,73728,111275,61440,49152,24576],#[(-235203),(-222915),(-198339),0,2048,(-198339),(-222915),(-235203)]],(-21),(-159939),2^60⟩),(⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[19797,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,(-38229),(-38229),(-19797),(-19797),(-38229),(-38229),0],#[0,0,0,0,0,0,0,0]],(-21),(-33621),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[0,49152,81920,136533,136533,106130,89746,56978],#[(-56978),(-7826),24942,41326,211578,24942,(-7826),0]],(-21),100352,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-81920),(-32768),0,63488,63488,0,(-32768),(-16067)],#[0,49152,81920,281161,282478,115005,247954,65853]],(-21),84285,2^60⟩),(⟨EasternCensus.owner74,false,#[#[2341,26917,18432,24576,24576,0,34377,2341],#[(-73728),(-24576),0,92160,92160,2341,(-22235),(-16091)]],(-19),5413,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-16091),(-18432),0,6144,6144,(-18432),(-18432),(-16091)],#[(-6168),(-76069),(-26917),102083,102083,0,0,(-24576)]],(-21),(-15360),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[0,0,10240,0,0,10240,0,0],#[10240,10240,0,10240,10240,0,10240,10240]],(-14),10240,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-10240),(-10240),0,(-10240),(-10240),0,(-10240),(-10240)],#[0,0,(-10240),0,0,(-10240),0,0]],(-14),(-10240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[563200,279211,256683,258731,258731,256683,279211,563200],#[49835,72363,94891,92843,92843,94891,72363,153600]],(-14),351574,2^60⟩,⟨EasternCensus.owner76,true,#[#[49152,26624,(-2048),0,0,(-2048),20480,304469],#[60757,(-20480),2048,0,0,2048,(-20480),(-49152)]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[10240,(-10240),0,(-20480),(-20480),0,(-10240),10240],#[(-40960),(-20480),(-30720),0,(-10240),(-30720),(-20480),(-40960)]],(-14),(-30720),2^60⟩,⟨EasternCensus.owner77,true,#[#[40277,(-10240),0,(-20480),(-20480),0,(-10240),40277],#[(-10240),10240,0,30720,20480,0,10240,(-10240)]],(-14),0,2^60⟩),(⟨EasternCensus.owner78,false,#[#[12288,2779,47787,0,0,12288,19749,12288],#[0,(-7461),0,12288,14336,0,9509,0]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-12288),0,(-12288),(-12288),0,(-12288),0],#[0,12288,0,12288,14336,0,12288,0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[18432,(-7461),(-25893),(-25893),(-25893),(-18432),0,18432],#[(-107496),(-89064),0,(-63171),110592,(-63171),(-81603),(-100035)]],(-14),(-89064),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-383707),(-402139),(-420571),(-428032),(-428032),(-420571),(-402139),(-383707)],#[0,18432,36864,44325,44325,36864,18432,0]],(-14),(-383707),2^60⟩),(⟨EasternCensus.owner81,false,#[#[255317,51200,22528,0,0,22528,51200,43691],#[(-43691),(-51200),(-22528),0,0,(-22528),(-51200),(-43691)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,7509,(-21163),(-43691),(-43691),(-21163),7509,211627],#[0,(-7509),21163,43691,43691,21163,(-7509),0]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[78507,61440,30720,0,0,30720,61440,240981],#[(-112640),(-95573),(-64853),(-34133),(-34133),(-64853),(-95573),(-112640)]],(-14),(-34133),2^60⟩,⟨EasternCensus.owner82,true,#[#[179541,0,(-30720),(-61440),(-61440),(-30720),0,179541],#[(-17067),0,30720,61440,61440,30720,0,(-17067)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[32256,15872,16384,0,65243,0,(-5778),(-22162)],#[(-940763),(-957147),(-962926),(-979310),(-914066),(-979310),(-978798),(-995182)]],(-14),(-962926),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-66560),(-50176),(-44398),(-28014),38107,(-15872),(-10094),0],#[(-50176),(-40082),(-34304),(-38546),(-22162),(-5778),0,16384]],(-14),(-50176),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],7,5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,402091,183296,547135,397312,606891,164864,3118080,155648,706950,846214,1774544,111957,402095,183296,1444157,973776,571051,402091,4887552,421888,606891,402091,402093,204118,6974464,223232,402094,466944,402091,581291,6773760,32768,376491,449536,2000119,32768,5152768,32768,1001131,402093,402091,32768,7275520,183296,1108651,449536,1030827,32768,1665000,530091,4963328,504491,402091,32768,8881152,32768,402091,1600147,402095],#[0,2886995,1938773,1543509,1543509,1938773,2852547,0,0,1543509,890880,602112,602112,890880,1543509,2859373,1938773,890880,360448,131072,131072,360448,890880,1947648,1543509,602112,131072,0,0,131072,602112,1543509,1543509,602112,131072,0,0,131072,602112,1543509,1941110,890880,360448,131072,131072,360448,890880,0,0,1550970,890880,602112,602112,890880,1550970,2872978,0,2860005,1938773,1543509,1543509,1938773,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518783,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924393598
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-11996)⟩,⟨1,1,(-1316)⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠6 ∧ s≠15) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠6 ∧ s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m90,m90,m90,m90,m90,m90,m90,m90,m90,m90,m90,m2,m90,m90,m90,m90,m90,m90,m90,m90,m90,m90,m90,m4,m90,m90,m90,m90,m90,m5,m90,m90,m90,m90,m90,m7,m90,m90,m90,m91,m90,m9,m90,m90,m90,m90,m90,m10,m90,m90,m90,m90,m90,m90,m90,m87,m90,m90,m90,m12,m90,m90,m90,m90]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[(-1064277),(-1062229),(-1058133),(-1051989),(-1051989),(-1058133),(-1056085),(-1051989),(-1045845),(-1043797),(-1039701),(-1045845),(-1043797),(-1039701),(-1035605)]) (.tiny #[0,683,(-1365),0,(-2048),(-1365),(-683),0,682,(-1365),0,(-2048),(-1365),(-682),0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-11996) #[0,41986,83972,125958,167944,209930]) (.straight 1 (-1316) #[0,4606,9212,13818,18424,23030]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[(-246491),(-221915),(-236105),(-211529),(-195438),(-179054),(-154478),(-138386),(-113811),(-97719),(-81335),(-57052),(-40668),(-16092),0]) (.straight 1 (-8192) #[0,15799,56759,19164]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,(-43691),(-4096),(-4096)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,0,(-38229),(-38229)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart0b5812a823
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdc17f33c1c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner12,false,(Array.replicate 11 #[(-1456),(-1040),(-624),(-208),208,624,1040,1456]),(-76),(-208),2^60⟩,⟨EasternCensus.owner12,true,(Array.replicate 11 #[(-3647),(-2605),(-1563),(-521),521,1563,2605,3647]),(-84),3647,2^60⟩),(⟨EasternCensus.owner34,false,#[#[2048,(-4096),(-2048),0,(-2048),(-4096),(-4096),(-2048)],#[(-2048),0,2048,4096,4096,2048,0,2048],#[(-4096),(-2048),0,2048,2048,0,(-2048),0]],(-18),(-4096),2^60⟩,⟨EasternCensus.owner34,true,#[#[2048,0,2048,0,0,2048,0,2048],#[(-2048),0,(-2048),43744,0,(-2048),0,(-2048)],#[(-2048),0,2048,0,131995,0,0,(-2048)]],(-28),(-2048),2^60⟩)),((⟨EasternCensus.owner43,false,(Array.replicate 6 #[3605,2575,1545,515,(-515),(-1545),(-2575),(-3605)]),(-44),(-1030),2^60⟩,⟨EasternCensus.owner43,true,(Array.replicate 6 #[3647,2605,1563,521,(-521),(-1563),(-2605),(-3647)]),(-42),0,2^60⟩),(⟨EasternCensus.owner64,false,#[#[(-19996),(-23570),(-17426),(-21001),(-2569),3575,0,6144],#[(-29714),(-23570),(-27145),(-8713),104225,(-6144),0,(-3575)],#[(-1691049),(-1731486),(-1713054),(-1518074),(-1505174),(-1694622),(-1707916),(-1664908)]],(-26),(-1731487),2^60⟩,⟨EasternCensus.owner64,true,#[#[(-6144),0,28681,(-11155),(-6270),1310,7454,2443],#[6144,1133,8713,14857,19742,13598,8587,14731],#[(-8713),(-2569),(-6144),0,6144,12288,6144,(-126)]],(-28),8461,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[23840,8446,3908,0,0,7456,15648,23840],#[(-16384),(-8192),0,81854,7456,3548,(-989),(-9181)]],(-14),7456,2^60⟩,⟨EasternCensus.owner67,true,#[#[0,(-8446),(-16638),(-23840),(-23840),(-15648),(-8069),0],#[(-1122492),(-1114423),(-1106843),(-1098651),(-1031203),(-1105854),(-1114046),(-1122238)]],(-14),(-1122492),2^60⟩),(⟨EasternCensus.owner68,false,#[#[1103566,1128142,1136334,1160910,1179130,1187322,1211898,1220090],#[(-1103566),(-1078990),(-1070798),(-1046222),(-1005252),(-1019809),(-995233),(-987041)],#[(-32768),(-8192),0,24576,131082,50989,75565,83757]],(-28),200281,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-37504),(-47909),(-64604),(-62691),(-91703),(-108399),(-118803),(-135498)],#[37504,27100,10404,0,(-16695),(-33390),(-43795),(-60490)],#[70895,60490,43795,33390,80706,0,(-10404),(-27100)]],(-14),(-29313),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[26624,26624,26624,26624,26624,26624,26624,26624],#[(-26624),(-26624),(-26624),(-26624),(-26624),(-26624),(-26624),(-26624)],#[20480,0,0,0,0,0,0,20480]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,(-20480),(-20480),(-20480),(-20480),(-20480),(-20480),0]],(-21),(-16384),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-975528),(-942760),(-918184),(-889856),(-889856),(-918184),(-942760),(-979624)],#[(-69632),(-36864),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),(-973992),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-52279),(-15415),9161,21449,21449,12288,0,(-24576)],#[(-27703),9161,33737,46025,46025,33737,9161,0]],(-21),22985,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[74240,74240,74240,74240,74240,74240,74240,74240],#[(-78848),(-78848),(-78848),(-66560),(-66560),(-78848),(-78848),(-54272)],#[0,0,0,0,0,0,4096,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[72192,72192,72192,72192,72192,72192,72192,72192],#[0,0,0,12288,12288,0,0,0],#[0,0,0,0,0,0,377,0]],(-21),76800,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-1068017),(-1018865),(-986097),(-943849),(-969713),(-986097),(-1018865),(-1056529)],#[(-1679389),(-1630237),(-1597469),(-1581085),(-1581085),(-1597469),(-1630237),(-1667901)]],(-21),(-2635566),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-70432),(-32768),0,66407,16384,0,(-16384),(-48775)],#[61863,16007,48775,65159,65159,48775,16384,0]],(-21),18432,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[0,34850,59426,59426,34850,134432,24576,0],#[(-1294917),(-1252864),(-1228288),(-1228288),(-1252864),(-1263138),(-1263138),(-1287714)]],(-19),(-1225216),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-122880),(-49152),0,24576,24576,14680,(-9896),(-34850)],#[(-39135),(-49152),0,119330,119330,0,(-24953),(-34850)]],(-21),(-7202),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-246407),(-246407),(-246407),(-256647),(-256647),(-246407),(-239204),(-246407)],#[(-670481),(-677683),(-670481),(-659824),(-660241),(-670481),(-670481),(-670481)]],(-14),(-916888),2^60⟩,⟨EasternCensus.owner75,true,#[#[9863,(-377),9863,(-377),(-377),21092,0,9863],#[0,9863,0,10240,12116,0,10240,0]],(-14),9863,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,(-288768),(-311296),(-303104),(-303104),(-311296),(-282624),0],#[71680,(-14336),8192,0,0,8192,(-14336),71680]],(-14),(-303104),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-28672),0,(-28672),(-20480),(-20480),(-28672),0,(-28672)],#[22528,0,22528,14336,14336,22528,0,22528]],(-14),(-6144),2^60⟩),(⟨EasternCensus.owner77,false,#[#[(-23264),(-75334),(-92896),(-113376),(-113376),(-92896),(-72416),(-23264)],#[(-842464),(-801126),(-801504),(-781024),(-781024),(-801504),(-819065),(-839545)]],(-14),(-894400),2^60⟩,⟨EasternCensus.owner77,true,#[#[0,(-20480),(-26968),(-44320),(-44320),(-23840),(-3360),17120],#[(-20480),0,20480,40960,40960,23607,17120,(-3360)]],(-14),(-3361),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-272384),(-284672),(-272384),(-284672),(-284672),(-247808),(-284672),(-272384)],#[(-700177),(-687889),(-700177),(-687889),(-687889),(-700177),(-687889),(-700177)]],(-14),(-972561),2^60⟩,⟨EasternCensus.owner78,true,#[#[12288,12288,12288,0,0,12288,2735,12288],#[0,9553,0,12288,12288,0,0,0]],(-14),12288,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-532480),(-550912),(-569344),(-587776),(-569344),(-562141),(-543709),(-518009)],#[(-203655),(-185223),(-166791),0,0,(-159588),(-178020),(-196452)]],(-14),(-728932),2^60⟩,⟨EasternCensus.owner79,true,#[#[92160,73728,55296,0,377,55673,74105,64457],#[0,(-9648),45648,196452,64457,46025,(-9271),(-27703)]],(-14),64457,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner80,false,#[#[49152,61440,49152,113355,0,27296,39584,27296],#[0,(-12288),15008,27296,15008,(-21856),(-34144),(-21856)]],(-14),27296,2^60⟩,⟨EasternCensus.owner80,true,#[#[(-1172913),(-1185201),(-1197489),(-1234353),(-1111428),(-1185201),(-1197489),(-1196514)],#[23601,269229,12288,213322,207178,49152,12288,0]],(-14),(-1172913),2^60⟩),(⟨EasternCensus.owner81,false,#[#[16384,28672,0,(-16384),(-16384),0,28672,16384],#[(-16384),(-28672),0,16384,16384,0,(-28672),(-16384)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[178176,149504,120832,104448,104448,120832,149504,358400],#[(-124928),(-96256),(-67584),(-51200),(-51200),(-67584),(-96256),(-124928)]],(-14),53248,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[239616,55296,24576,0,0,30720,55296,67584],#[(-43008),(-30720),(-6144),24576,24576,0,(-30720),(-61440)]],(-14),24576,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-12288),(-43008),(-67584),(-67584),(-43008),(-12288),0],#[(-43008),(-30720),0,24576,24576,0,(-30720),(-43008)]],(-14),(-43008),2^60⟩),(⟨EasternCensus.owner83,false,#[#[109321,95620,79236,119594,79236,30084,16384,0],#[95620,79236,65536,49152,0,16384,0,(-13700)]],(-14),95620,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-106412),(-90028),(-77853),0,16695,(-30931),(-18756),(-2372)],#[(-106412),(-90028),(-77853),0,(-47315),(-30931),(-18756),(-2372)]],(-14),(-108784),2^60⟩)))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252669,155648,476160,183296,501861,391168,602112,164864,3118080,155648,678786,832513,2064563,182272,329731,329728,329730,985089,329728,(-186368),4887552,329728,329728,329728,329731,329728,6974464,210944,329735,460800,329728,576512,6773760,32768,329728,443392,329733,32768,5152768,32768,329731,329735,329728,32768,7275520,183296,329734,422912,329731,32768,1675216,525312,329734,499712,329728,32768,8881152,32768,430080,329735,1420222],#[0,2858698,1936673,1548288,1548288,1939800,2859075,0,0,1548288,897024,602112,602112,897024,1548665,2891229,1936670,897024,360448,131072,131072,360448,897024,1964373,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,1548288,1936671,897024,360448,131072,131072,360448,897024,0,0,1555491,897024,602112,602112,897024,1555868,2889877,0,2865893,1939591,1548288,1548288,1942712,2866270,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[25],#[17],#[4,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,13690942867206307773,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351781502
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,416⟩,⟨1,1,1042⟩),(8,⟨1,1,(-1030)⟩,⟨1,1,(-1042)⟩)]
theorem extraOK:∀i s:Cell,(i=55 → s≠1 ∧ s≠6 ∧ s≠57 ∧ s≠62) → chart.extra i s=true:=by
 have blocked55:∀s:Cell,s≠1 ∧ s≠6 ∧ s≠57 ∧ s≠62 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h55
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m92,m92,m92,m92,m92,m92,m92,m92,m92,m92,m92,m2,m92,m92,m92,m92,m92,m92,m92,m92,m92,m92,m92,m4,m92,m92,m92,m92,m92,m5,m92,m92,m92,m92,m92,m7,m92,m92,m92,m92,m92,m9,m92,m92,m92,m92,m92,m10,m92,m92,m92,m92,m92,m92,m92,m93,m92,m92,m92,m12,m92,m92,m92,m92]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 416 #[0,(-1456),(-2912),(-4368),(-5824),(-7280),(-8736),(-10192),(-11648),(-13104),(-14560),(-16016)]) (.straight 1 1042 #[0,(-3647),(-7294),(-10941),(-14588),(-18235),(-21882),(-25529),(-29176),(-32823),(-36470),(-40117)]) rfl rfl rfl EasternCensus.covers12,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[0,(-6144),(-4096),(-2048),(-4096),(-6144),(-6144),(-4096),(-2048),0,(-2048),(-4096),(-4096),(-2048),0]) (.tiny #[0,(-2048),0,(-2048),(-2048),(-2048),(-2048),0,(-2048),(-2048),(-2048),(-2048),0,(-2048),0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-1030) #[0,3605,7210,10815,14420,18025,21630]) (.straight 1 (-1042) #[0,3647,7294,10941,14588,18235,21882]) rfl rfl rfl EasternCensus.covers43,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-49710),(-53284),(-47141),(-50715),(-44571),(-48146),(-29714),(-23571),(-27145),(-21001),(-24576),(-6144),0,(-3575),2569]) (.tiny #[0,(-5011),1133,(-5011),(-10022),(-5137),2443,8587,2443,(-2568),2317,8461,16041,11030,17174]) rfl rfl rfl EasternCensus.covers64,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[0,24576,32768,57344,65536,83756,108332,116524,141100,149292,167513,192089,200281,224857,233049]) (.tiny #[0,(-10405),(-27100),(-37505),(-54200),(-70895),(-81299),(-97995),(-108399),(-125094),(-141789),(-152194),(-168889),(-179293),(-195988)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,26624,0,0]) (.straight 1 0 #[0,0,0,(-20480)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,74240,(-4608),(-4608)]) (.straight 1 0 #[0,72192,72192,72192]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137594+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartdc17f33c1c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart04a326afaf
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart04a326afaf.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart04a326afaf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart04a326afaf
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=57) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart04a326afaf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc3a2cdc958
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137609+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartc3a2cdc958.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137609+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartc3a2cdc958
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc3a2cdc958
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=62) (h40:q 39=6) : original q≤550436:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137609 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartc3a2cdc958
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad173bf561
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartad173bf561.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137604+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartad173bf561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartad173bf561
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=62) (h40:q 39=15) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartad173bf561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0b5812a823
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart0b5812a823.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137604+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart0b5812a823
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0b5812a823
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=62) (omit40:q 39≠6 ∧ q 39≠15) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart0b5812a823
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdc17f33c1c
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137594+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartdc17f33c1c.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137594+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartdc17f33c1c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdc17f33c1c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (omit56:q 55≠1 ∧ q 55≠6 ∧ q 55≠57 ∧ q 55≠62) : original q≤550376:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137594 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartdc17f33c1c
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch2(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=57):original q≤550468:=by
 exact le_trans (ActualChart04a326afaf.actual q p60 p30 p48 p36 p24 p12 p42 (by omega)) (by decide)
private theorem pricedBranch3a(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=62) (p40:q 39=6):original q≤550468:=by
 exact le_trans (ActualChartc3a2cdc958.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)) (by decide)
private theorem pricedBranch3ba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=62) (p40:q 39=15):original q≤550468:=by
 exact le_trans (ActualChartad173bf561.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)) (by decide)
private theorem pricedBranch3bb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=62) (o40:q 39≠6 ∧ q 39≠15):original q≤550468:=by
 exact le_trans (ActualChart0b5812a823.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind)) (by decide)
private theorem pricedBranch3b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=62) (o40:q 39≠6):original q≤550468:=by
 by_cases e:q 39=15
 · exact pricedBranch3ba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch3bb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind)
private theorem pricedBranch3(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=62):original q≤550468:=by
 by_cases e:q 39=6
 · exact pricedBranch3a q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch3b q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
private theorem pricedBranchother(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (o56:q 55≠1 ∧ q 55≠6 ∧ q 55≠57 ∧ q 55≠62):original q≤550468:=by
 exact le_trans (ActualChartdc17f33c1c.actual q p60 p30 p48 p36 p24 p12 p42 (by grind)) (by decide)
theorem whichTwoEastern56SeatsAfter42AtEight(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8)(high:550468<original q):q 55=1 ∨ q 55=6:=by
 by_cases e0:q 55=1
 · exact Or.inl e0
 by_cases e1:q 55=6
 · exact Or.inr e1
 by_cases e2:q 55=57
 · exact False.elim ((not_le_of_gt high) (pricedBranch2 q p60 p30 p48 p36 p24 p12 p42 e2))
 by_cases e3:q 55=62
 · exact False.elim ((not_le_of_gt high) (pricedBranch3 q p60 p30 p48 p36 p24 p12 p42 e3))
 exact False.elim ((not_le_of_gt high) (pricedBranchother q p60 p30 p48 p36 p24 p12 p42 (by grind)))
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.whichTwoEastern56SeatsAfter42AtEight
