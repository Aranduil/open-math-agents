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
namespace OriginalBoard8.Tariffs.ActualChart8a9f489e50
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-5432),(-3880),(-2328),(-776),776,2328,3880,5432]),(-44),(-3880),2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1813),(-1295),(-777),(-259),259,777,1295,1813]),(-36),(-3367),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-2548),(-1820),(-1092),(-364),364,1092,1820,2548]),(-46),(-1092),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-17427),(-11283),(-5139),(-3761),0,3761,9905,16049],#[(-49525),(-43381),(-37237),(-31093),(-27332),(-23571),(-19810),(-16049)],#[0,6144,16384,22528,24576,26624,28672,33476]],(-18),(-25284),2^60⟩,⟨EasternCensus.owner34,true,#[#[643646,641598,639550,641598,643646,641598,643646,669185],#[(-122983),(-125031),(-122983),(-120935),(-122983),(-120935),(-118887),(-120935)],#[(-703801),(-701753),(-699705),(-693561),(-691513),(-693561),(-699705),(-693561)]],(-28),(-179042),2^60⟩),(⟨EasternCensus.owner38,false,(Array.replicate 6 #[(-266),(-190),(-114),(-38),38,114,190,266]),(-53),1916,2^60⟩,⟨EasternCensus.owner38,true,(Array.replicate 6 #[(-2548),(-1820),(-1092),(-364),364,1092,1820,2548]),(-61),8088,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner41,false,#[#[61242,65338,69434,65338,216483,65338,69434,65338],#[(-69434),(-65338),(-69434),(-65338),(-61242),(-65338),(-61242),(-65338)],#[(-86016),(-81920),(-86016),(-81920),0,(-81920),(-77824),(-81920)]],(-26),(-81920),2^60⟩,⟨EasternCensus.owner41,true,#[#[(-12288),(-24576),(-38807),(-27744),(-65325),100249,(-91844),(-106074)],#[12288,0,(-14231),(-26519),(-40749),(-54980),(-67268),(-81498)],#[26519,14231,0,(-12288),(-26519),(-40749),(-53037),(-67268)]],(-12),(-63173),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-2009),(-1435),(-861),(-287),287,861,1435,2009]),(-49),3258,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[114688,102400,98304,86016,202294,36864,0,147489],#[0,(-4096),(-16384),(-28672),(-49152),(-77824),(-72733),(-103481)]],(-2),102400,2^60⟩,⟨EasternCensus.owner61,true,#[#[16748,12652,4096,0,(-12288),(-32768),(-61440),(-60786)],#[49598,45502,36945,32849,20561,81,(-28591),15124]],(-4),53693,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6069),(-4335),(-2601),(-867),867,2601,4335,6069]),(-35),1693,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-2415),(-1725),(-1035),(-345),345,1035,1725,2415]),(-35),2215,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6069),(-4335),(-2601),(-867),867,2601,4335,6069]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-2415),(-1725),(-1035),(-345),345,1035,1725,2415]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[217015,80869,230527,325515,209893,228325,234469,252901],#[(-239616),(-172032),(-116736),607142,(-43008),(-24576),(-6144),0]],(-26),234469,2^60⟩,⟨EasternCensus.owner65,true,#[#[0,67584,122880,216199,196608,227328,245760,251904],#[(-215040),(-147456),(-92160),(-49152),30887,0,6144,36864]],(-26),258048,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[283749,273329,281521,273329,293479,301671,309863,315859],#[(-328358),(-322755),(-314563),(-294413),(-225486),(-294413),(-286221),(-294413)]],(-14),(-12892),2^60⟩,⟨EasternCensus.owner67,true,#[#[9120,8192,0,(-2592),(-1902),6290,14482,14498],#[(-16400),(-16384),(-8192),0,690,(-1902),(-10094),(-6149)]],(-14),(-1902),2^60⟩),(⟨EasternCensus.owner68,false,#[#[98605,123181,143649,168225,188693,200668,225244,245711],#[(-98605),(-74029),(-53561),0,24263,32443,57019,77487],#[(-86004),(-61428),(-40960),0,24576,45044,69620,90088]],(-28),224918,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-12181),(-20373),(-28565),(-36757),0,(-53141),(-61333),(-69525)],#[12181,3989,(-4203),(-12395),(-20587),(-28779),(-36971),(-45163)],#[57344,49152,40960,32768,24576,16384,8192,0]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-6182),(-2300),(-1150),0,172,172,4228,5377],#[819897,767705,768855,772910,774060,774060,774232,855630],#[689483,678940,680090,684145,706350,685295,685995,725905]],(-21),1457268,2^60⟩,⟨EasternCensus.owner70,true,#[#[970050,971602,971602,973327,973327,973499,975051,975051],#[(-5174),(-5174),(-3450),(-3450),(-1897),(-1725),(-1725),0],#[6939,(-3450),(-1725),(-901),(-172),0,0,14034]],(-21),972247,2^60⟩),(⟨EasternCensus.owner71,false,#[#[0,12288,24576,36864,36864,69277,0,316],#[(-36864),(-24576),(-12288),0,125790,(-12288),(-36864),(-73728)]],(-7),1536,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-73728),(-36864),(-12288),40129,0,0,(-12288),(-36864)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-36864)]],(-21),(-35328),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-7630),(-5780),(-2425),(-2425),(-575),0,0,4630],#[739648,723792,723792,728422,728997,728997,730847,735477],#[(-5205),(-4630),0,0,575,2425,2425,30796]],(-21),728400,2^60⟩,⟨EasternCensus.owner72,true,#[#[12484,13059,14209,14209,15761,16911,16911,68385],#[(-12910),(-12335),(-11760),0,1552,(-10036),(-8886),42588],#[(-11484),(-9931),(-8782),(-8782),(-7632),(-7057),0,17241]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-31671),0,21641,120242,(-2935),(-52087),(-20361),4215],#[(-504859),(-476122),(-451546),(-329230),(-334839),(-395245),(-419821),(-468973)]],(-19),(-444260),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-73728),(-24576),0,0,0,(-24576),(-49152)],#[(-50286),(-29722),0,119160,24576,0,(-24576),(-24576)]],(-21),(-21504),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[21210,0,10240,0,19058,29298,39538,45487],#[124545,130494,140734,159792,170032,159792,170032,159792]],(-14),170032,2^60⟩,⟨EasternCensus.owner75,true,#[#[10299,59,(-38),(-10278),(-10240),0,3736,13976],#[(-24216),(-13976),(-10240),0,38,(-10202),(-10299),(-20539)]],(-14),(-10240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[45056,22528,0,1646,1818,383,22911,383],#[44673,22145,44673,43238,43410,45056,22528,0]],(-14),45056,2^60⟩,⟨EasternCensus.owner76,true,#[#[1024237,1001709,979181,981401,982953,982094,1004622,1307367],#[827047,753211,776927,774879,776431,778652,756124,733596]],(-14),1757832,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[651109,518442,538922,559402,610398,630878,651358,683910],#[(-40960),(-20480),0,50996,71476,91956,112436,91956]],(-14),630878,2^60⟩,⟨EasternCensus.owner77,true,#[#[160090,20480,0,65248,65248,50005,69229,89709],#[(-69229),(-48749),(-29525),7668,0,20480,0,(-20480)]],(-14),20480,2^60⟩),(⟨EasternCensus.owner78,false,#[#[521683,502460,514748,502460,525614,537902,532982,545270],#[(-30522),(-18234),(-23154),0,12288,0,12288,0]],(-14),514748,2^60⟩,⟨EasternCensus.owner78,true,#[#[12706,1280,26130,(-7241),(-5155),7133,0,12288],#[(-7241),5047,(-2086),13112,12288,0,3767,(-5612)]],(-14),5047,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[(-8038),(-39121),(-57553),(-75985),(-57553),(-18432),0,27695],#[(-75985),(-57553),(-18432),0,18432,0,(-18432),(-36864)]],(-14),(-57553),2^60⟩,⟨EasternCensus.owner79,true,#[#[12383,(-6049),(-24481),(-37707),(-36864),(-18432),0,18432],#[(-6049),12383,30815,49247,214075,36864,18432,0]],(-14),12383,2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-746207),(-717535),(-746207),(-769137),(-768965),(-745824),(-717152),(-714048)],#[714048,717152,745824,768965,769137,746207,717535,749780]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[1727378,1698706,1670034,1647679,1649231,1672947,1701619,1701511],#[(-52280),(-52388),(-22528),0,1552,(-20803),(-49475),(-78147)]],(-14),1649231,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[0,(-168928),(-199437),(-230157),(-229985),(-199265),(-168545),(-140865)],#[(-28063),(-383),30337,61057,61229,30509,0,0]],(-14),(-168928),2^60⟩,⟨EasternCensus.owner82,true,#[#[1131356,1133102,1107264,1072448,1074000,1105295,1136015,1334369],#[(-27381),(-2913),28382,59102,60654,30107,0,1746]],(-14),1133102,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-16384),0,(-16384),0,(-16384),(-65536),(-81920),(-98304)],#[32768,16384,0,28985,(-65536),(-49152),(-65536),(-49152)]],(-14),(-65536),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-159637),(-143253),(-126869),(-65536),(-16384),0,16384,0],#[(-231434),(-247818),(-231434),(-170101),(-120949),(-104565),(-88181),(-71797)]],(-14),(-231434),2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256598,156827,1129150,185138,2048000,398849,732283,167810,3118080,158594,1130328,1129149,1129149,1129148,1129149,199520,3325952,945863,598682,1129148,4887552,1129154,1129150,778535,1425052,1129150,6974464,1129150,1129148,465590,1129150,2124800,6773760,32768,1129150,448182,4849664,32768,5152768,32768,1129150,1129150,1129150,32768,7275520,185138,1129150,1129150,1011933,32768,1129148,534373,4963328,503379,1129150,32768,8881152,32768,497341,1134114,1129148],#[0,0,1922795,1530636,1532054,1938118,2853078,0,0,1530060,888482,599716,601266,890207,1539991,2878227,1919897,887908,357400,131072,131072,359584,891358,1939268,1533138,599139,131072,0,0,131072,602052,0,0,599311,131072,0,0,131244,602224,1562437,1954701,893112,359068,131072,131072,361138,896561,0,0,1569181,895537,600097,601649,897604,1579111,0,0,2877843,1955850,1567055,1567785,0,2937010,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[],#[9],#[5,10],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 6809020417676672636
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,1552⟩),(5,⟨1,1,518⟩,⟨1,1,728⟩),(7,⟨1,1,76⟩,⟨1,1,728⟩),(9,⟨1,1,0⟩,⟨1,1,574⟩),(11,⟨1,1,1734⟩,⟨1,1,690⟩),(13,⟨1,1,1734⟩,⟨1,1,690⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m0,m0,m0,m0,m0,m0,m0,m1,m0,m0,m0,m2,m0,m0,m0,m0,m0,m0,m0,m3,m0,m0,m0,m4,m0,m0,m0,m0,m0,m5,m0,m0,m0,m0,m6,m7,m0,m0,m0,m8,m0,m9,m0,m0,m0,m0,m0,m10,m0,m0,m0,m0,m0,m0,m0,m11,m0,m0,m0,m12,m0,m0,m0,m0]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1552 #[0,(-5432),(-10864),(-16296),(-21728),(-27160),(-32592),(-38024)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 518 #[0,(-1813),(-3626),(-5439),(-7252),(-9065),(-10878),(-12691)]) (.straight 1 728 #[0,(-2548),(-5096),(-7644),(-10192),(-12740),(-15288),(-17836)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-66952),(-60808),(-54664),(-53286),(-49525),(-45764),(-39620),(-33476),(-27332),(-23571),(-19810),(-16049),(-12288),(-6144),0]) (.tiny #[520663,518615,516567,514519,516567,518615,516567,518615,520663,518615,520663,522711,520663,522711,548250]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 76 #[0,(-266),(-532),(-798),(-1064),(-1330),(-1596)]) (.straight 1 728 #[0,(-2548),(-5096),(-7644),(-10192),(-12740),(-15288)]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[(-8192),(-4096),(-8192),(-4096),0,(-4096),0,(-4096),0,(-4096),0,4096,0,4096,0]) (.tiny #[0,(-12288),(-26519),(-38807),(-53038),(-67268),(-79556),(-93787),(-106075),(-120305),(-132593),(-146824),(-161054),(-173342),(-187572)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 574 #[0,(-2009),(-4018),(-6027),(-8036),(-10045),(-12054)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1734 #[0,(-6069),(-12138),(-18207),(-24276),(-30345)]) (.straight 1 690 #[0,(-2415),(-4830),(-7245),(-9660),(-12075)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1734 #[0,(-6069),(-12138),(-18207),(-24276)]) (.straight 1 690 #[0,(-2415),(-4830),(-7245),(-9660)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[0,24576,45044,69620,90088,102063,126639,147106,171682,192150,233111,257687,278154,302730,323198]) (.straight 1 (-8192) #[0,(-12181),0,57344]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[813715,761523,762673,766555,767705,767877,767877,769027,773082,774232,774232,774404,778460,779609,861007]) (.tiny #[964876,964876,966428,966428,968152,968152,968325,969877,969877,971601,971601,971774,973326,973326,975051]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[732018,716162,716162,718012,721367,721367,723217,723792,723792,728422,728997,728997,730847,735477,740107]) (.tiny #[(-426),149,724,1299,1874,2448,3023,4173,4173,5323,6875,6875,8025,59499,110973]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChart8a9f489e50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart67f672600e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner3,false,(Array.replicate 21 #[(-252),(-180),(-108),(-36),36,108,180,252]),(-140),(-252),2^60⟩,⟨EasternCensus.owner3,true,(Array.replicate 21 #[49,35,21,7,(-7),(-21),(-35),(-49)]),(-142),35,2^60⟩),(⟨EasternCensus.owner4,false,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-95),512,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-203),(-145),(-87),(-29),29,87,145,203]),(-105),686,2^60⟩)),((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-4347),(-3105),(-1863),(-621),621,1863,3105,4347]),(-44),(-3105),2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1533),(-1095),(-657),(-219),219,657,1095,1533]),(-44),(-1095),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-5026),(-3590),(-2154),(-718),718,2154,3590,5026]),(-38),(-7898),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[7947,8135,8856,9044,9765,9954,14943,21444],#[(-7947),(-7226),(-7037),(-2048),0,188,909,1098],#[(-8135),(-3146),(-1098),(-909),(-188),0,2048,909]],(-18),1818,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-1097662),(-1095614),(-1097662),(-1094914),(-1092866),(-1094214),(-1092166),(-1093514)],#[1097662,1099710,1098362,1101110,1099062,1101809,1103857,1101809],#[(-2308588),(-2309936),(-2307888),(-2305840),(-2306489),(-2304441),(-2306489),(-2303741)]],(-28),(-2300294),2^60⟩),(⟨EasternCensus.owner38,false,(Array.replicate 6 #[(-1533),(-1095),(-657),(-219),219,657,1095,1533]),(-61),5478,2^60⟩,⟨EasternCensus.owner38,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-53),1536,2^60⟩)),((⟨EasternCensus.owner41,false,#[#[(-47285),(-43189),(-39093),(-26805),(-22709),(-18613),(-14517),(-10421)],#[(-26443),(-22347),(-18251),(-5963),0,2229,6325,10421],#[(-28672),(-24576),(-20480),(-8192),32102,0,4096,8192]],(-26),(-32768),2^60⟩,⟨EasternCensus.owner41,true,#[#[(-1573078),(-1585366),(-1597654),(-1609942),(-1622230),(-1634518),(-1646806),(-1659094)],#[(-1942991),(-1955279),(-1967567),(-1979855),(-1992143),(-2004431),(-2016719),(-2029007)],#[12288,0,(-12288),(-24576),(-36864),(-49152),(-61440),(-73728)]],(-12),(-3585701),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-4641),(-3315),(-1989),(-663),663,1989,3315,4641]),(-49),5514,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner61,false,#[#[13675,1387,42630,(-14997),(-35477),42415,0,(-75945)],#[4096,0,(-12288),(-24576),(-45056),(-73728),(-110592),(-155648)]],(-2),5483,2^60⟩,⟨EasternCensus.owner61,true,#[#[12288,8192,4096,0,102414,0,(-61440),(-98304)],#[45056,40960,36864,32768,20480,0,(-28672),(-65536)]],(-4),49152,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1533),(-1095),(-657),(-219),219,657,1095,1533]),(-35),2341,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-5026),(-3590),(-2154),(-718),718,2154,3590,5026]),(-35),1842,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1533),(-1095),(-657),(-219),219,657,1095,1533]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-5026),(-3590),(-2154),(-718),718,2154,3590,5026]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[0,67584,122880,310964,196608,248943,221184,227328],#[0,67584,443890,916347,311277,215040,221184,227328]],(-26),448512,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-294912),(-215040),(-147456),(-92160),(-49152),(-18432),0,6144],#[0,67584,122880,165888,315392,215040,221184,301056]],(-26),227328,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[(-1421074),(-1442068),(-1449397),(-1457589),(-1439602),(-1431410),(-1423218),(-1416042)],#[(-15368),(-8192),0,17988,65311,17988,10658,2466]],(-14),(-1431410),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-1802),(-1097),(-8192),(-16384),(-8192),0,8192,16384],#[(-16384),(-8192),0,8192,16384,8192,1097,1802]],(-14),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-44146),(-19570),0,40960,69669,85106,109682,129252],#[(-153828),(-129252),(-109682),(-68722),(-44146),(-24576),0,19570],#[(-109682),(-85106),(-65536),(-24576),0,19570,44146,63716]],(-28),27762,2^60⟩,⟨EasternCensus.owner68,true,#[#[8192,0,(-8192),(-16384),(-24576),(-32768),(-40960),114254],#[(-8192),(-16384),(-24576),(-32768),(-40960),(-49152),(-57344),(-65536)],#[49152,40960,32768,24576,16384,8192,0,(-8192)]],(-14),(-8192),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-4429),6436,(-4096),(-3332),(-2567),(-2783),(-2018),(-1470)],#[57745,(-764),0,764,1098,1098,1862,65338],#[16484,(-2411),(-1862),(-1098),(-366),(-549),0,24581]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[40794,41405,43089,45323,46648,46709,48943,50628],#[0,(-54724),(-52489),(-49315),(-48930),(-48869),(-47185),(-44950)],#[12032,(-1875),0,1684,11312,3979,5304,40269]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-42953),(-18377),0,60221,12288,0,(-24576),(-44404)],#[(-42953),(-24576),0,12288,53657,0,(-24576),(-61440)]],(-7),(-29129),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-44577),(-7713),16863,64561,74925,36864,24576,0],#[0,36864,61440,227486,73728,61440,36864,44577]],(-21),75264,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-784817),(-784085),(-783497),(-783719),(-783353),(-782400),(-782034),(-782034)],#[(-990534),(-1011605),(-1011017),(-1010285),(-997631),(-1009919),(-1009553),(-1008599)],#[(-705),(-2052),(-1686),(-1686),(-954),(-366),0,7392]],(-21),(-1790717),2^60⟩,⟨EasternCensus.owner72,true,#[#[(-8824),(-6687),(-4629),(-2571),(-1286),0,0,2909],#[11933,(-6253),(-4195),11842,0,0,1286,4195],#[(-1286),0,2909,4968,7539,7539,14642,26952]],(-21),3322,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-66958),0,6770,6770,(-17806),(-66958),30741,6770],#[(-48396),(-24576),0,150523,73728,73728,49152,0]],(-19),9842,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-1715370),(-1641642),(-1592490),(-1567914),(-1558286),(-1558286),(-1558286),(-1582862)],#[(-2258204),(-2231330),(-2184299),(-2159723),(-2089779),(-2184299),(-2184299),(-2174672)]],(-21),(-3739514),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[(-1172794),(-1183034),(-1172794),(-1167224),(-1167002),(-1156762),(-1162048),(-1170240)],#[(-2553),(-10745),(-16031),(-5791),(-5569),0,10240,0]],(-14),(-1172794),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-18689),(-8449),1791,(-8449),1791,9983,(-257),0],#[(-1593045),(-1592788),(-1603028),(-1594836),(-1571502),(-1594836),(-1584596),(-1574356)]],(-14),(-1593045),2^60⟩),(⟨EasternCensus.owner76,false,#[#[66297,88825,66297,68092,68388,66340,93104,115632],#[(-115632),(-88868),(-66340),(-68388),(-68092),(-66297),(-88825),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[274433,0,(-20686),(-19837),(-18595),(-20332),6017,303508],#[71724,(-2196),20332,18595,19837,25997,0,(-22528)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[65558,(-41254),(-20774),(-294),0,(-16750),3895,65421],#[(-65629),(-44984),(-24504),(-41254),(-40960),(-20480),0,98645]],(-14),(-41254),2^60⟩,⟨EasternCensus.owner77,true,#[#[48021,40673,(-33899),(-13419),0,20480,40960,66610],#[(-1765048),(-1744568),(-1724088),(-1690078),(-1690189),(-1669709),(-1690189),(-1751629)]],(-14),(-1703608),2^60⟩),(⟨EasternCensus.owner78,false,#[#[16959,1996,(-10292),0,222,17464,29752,17464],#[(-17464),(-29752),(-12510),6424,0,10292,(-1996),(-3865)]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-1211513),(-1223801),(-1211513),(-1223801),(-1211513),(-1199225),(-1205112),(-1192824)],#[0,12288,6401,18689,30977,18689,30977,18689]],(-14),(-1192824),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-1395013),(-1435830),(-1491126),(-1539807),(-1484511),(-1429215),(-1410783),(-1386916)],#[(-25046),(-6614),48682,103978,122410,103978,55296,0]],(-14),(-1417398),2^60⟩,⟨EasternCensus.owner79,true,#[#[36864,18432,0,(-18432),(-10131),8301,26733,45165],#[(-218018),(-199586),(-181154),(-162722),0,(-172853),(-191285),(-209717)]],(-14),(-172853),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-556463),(-760546),(-775427),(-797223),(-796857),(-774329),(-759730),(-767277)],#[0,(-7547),7053,29581,29947,8150,(-6731),7594]],(-14),(-767277),2^60⟩,⟨EasternCensus.owner81,true,#[#[(-29034),(-1934),(-20072),(-38474),(-37246),(-15878),192,0],#[(-29034),(-29226),(-13157),8212,9440,(-8962),(-27100),0]],(-14),(-29035),2^60⟩)))
def axisTuples6:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[(-7594),(-17845),(-48565),(-78553),(-78188),(-47468),(-16748),0],#[0,16748,47468,78188,78553,48565,17845,7594]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[58046,60570,29850,0,1228,31976,62696,87081],#[(-87081),(-62696),(-30506),(-1228),0,(-29850),(-60570),(-58046)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[144970,128586,112202,127478,80997,31845,16384,0],#[112202,95818,80357,95633,14821,0,(-16384),(-32768)]],(-14),112202,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-31845),(-16384),0,51907,101059,117443,133827,150211],#[(-16384),0,16384,68291,117443,133827,150211,165672]],(-14),133827,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114803,140361,258478,157711,(-598116),187512,2048000,398359,622403,166927,3118080,157711,869013,(-598116),(-596998),199513,2366173,(-598116),3325952,(-598116),(-598116),193154,4887552,456312,(-598116),(-596998),1876953,(-598115),6974464,209683,(-596999),467060,312207,2124800,6773760,32768,(-598115),449652,4849664,32768,5152768,32768,(-598114),1435574,263578,32768,7275520,187512,(-598115),450161,1026100,32768,(-596999),531483,4963328,513056,414389,32768,8881152,32768,456150,(-597000),1441157],#[0,0,1933824,1539178,0,1960268,2874904,0,0,1532747,887757,597816,599044,891910,1547680,2910173,1923973,886373,355576,131072,131072,359882,893842,1970150,1531771,597678,131072,0,0,131086,599805,0,1532503,598115,131072,0,0,131382,600171,1561146,1942161,887686,356889,131072,131072,361196,895156,0,0,1556387,890743,598991,600205,894323,1580611,0,0,2872415,1952041,1547276,1556963,0,2926366,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank20,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank24,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank28,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),bank30,(Tariff.axes axisTuples6.1.1 axisTuples6.1.2),(Tariff.axes axisTuples6.2.1 axisTuples6.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[]⟩
def freeChairs : ℕ := 6809020421971639916
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,72⟩,⟨1,1,(-14)⟩),(3,⟨1,1,0⟩,⟨1,1,58⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,1242⟩),(5,⟨1,1,438⟩,⟨1,1,1436⟩),(7,⟨1,1,438⟩,⟨1,1,0⟩),(9,⟨1,1,0⟩,⟨1,1,1326⟩),(11,⟨1,1,438⟩,⟨1,1,1436⟩),(13,⟨1,1,438⟩,⟨1,1,1436⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m13,m13,m13,m13,m13,m13,m13,m1,m13,m13,m13,m2,m13,m13,m13,m13,m13,m13,m13,m3,m13,m13,m13,m4,m13,m13,m13,m13,m13,m5,m13,m13,m13,m13,m14,m7,m13,m13,m13,m8,m13,m9,m13,m13,m13,m13,m13,m10,m13,m13,m13,m13,m13,m13,m13,m11,m13,m13,m13,m12,m13,m13,m13,m13]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 72 #[0,(-252),(-504),(-756),(-1008),(-1260),(-1512),(-1764),(-2016),(-2268),(-2520),(-2772),(-3024),(-3276),(-3528),(-3780),(-4032),(-4284),(-4536),(-4788),(-5040),(-5292)]) (.straight 1 (-14) #[0,49,98,147,196,245,294,343,392,441,490,539,588,637,686,735,784,833,882,931,980,1029]) rfl rfl rfl EasternCensus.covers3,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.straight 1 58 #[0,(-203),(-406),(-609),(-812),(-1015),(-1218),(-1421),(-1624),(-1827),(-2030),(-2233),(-2436),(-2639),(-2842)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1242 #[0,(-4347),(-8694),(-13041),(-17388),(-21735),(-26082),(-30429)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 438 #[0,(-1533),(-3066),(-4599),(-6132),(-7665),(-9198),(-10731)]) (.straight 1 1436 #[0,(-5026),(-10052),(-15078),(-20104),(-25130),(-30156),(-35182)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,188,909,1097,1818,2007,2728,2917,7906,9953,10142,10863,11052,16041,22542]) (.tiny #[0,2048,0,2048,700,3448,1400,4147,6195,4147,6895,5548,7595,9643,8295]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 438 #[0,(-1533),(-3066),(-4599),(-6132),(-7665),(-9198)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-73728),(-69632),(-65536),(-61440),(-57344),(-45056),(-40960),(-36864),(-32768),(-28672),(-16384),(-12288),(-8192),(-4096),0]) (.straight 1 (-12288) #[0,(-1573078),(-3516069),(-3503781)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 1326 #[0,(-4641),(-9282),(-13923),(-18564),(-23205),(-27846)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 438 #[0,(-1533),(-3066),(-4599),(-6132),(-7665)]) (.straight 1 1436 #[0,(-5026),(-10052),(-15078),(-20104),(-25130)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 438 #[0,(-1533),(-3066),(-4599),(-6132)]) (.straight 1 1436 #[0,(-5026),(-10052),(-15078),(-20104)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-197974),(-173398),(-153828),(-129252),(-109682),(-68722),(-44146),(-24576),0,19570,60530,85106,104676,129252,148822]) (.straight 1 (-8192) #[0,8192,0,49152]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[53316,(-5193),(-4429),(-4860),(-4096),(-3332),(-3547),(-2998),(-2234),(-1685),(-1685),(-921),(-372),392,63868]) (.tiny #[40794,(-13930),(-13319),(-11635),(-9401),(-8076),(-8015),(-5781),(-4096),(-2221),(-2160),(-476),1758,3443,5678]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[(-1775351),(-1796422),(-1795834),(-1795102),(-1795324),(-1794958),(-1794370),(-1793639),(-1793639),(-1793272),(-1792906),(-1791953),(-1791953),(-1791587),(-1790633)]) (.tiny #[3109,(-15077),(-13019),(-10882),(-8824),(-8824),(-7538),(-6253),(-4195),(-1286),0,0,1286,4195,7104]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples6.1.1 axisTuples6.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.2.1 axisTuples6.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart67f672600e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart18c4402808
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-8617),(-6155),(-3693),(-1231),1231,3693,6155,8617]),(-44),(-6569),2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-2702),(-1930),(-1158),(-386),386,1158,1930,2702]),(-44),(-1930),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-6566),(-4690),(-2814),(-938),938,2814,4690,6566]),(-40),(-8442),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-12356),(-14368),(-16380),(-18392),(-12262),(-6131),0,6131],#[12356,10344,16474,22605,28736,34867,40998,47128],#[(-22547),(-16416),(-10272),(-32),6112,8160,6112,0]],(-18),(-4025),2^60⟩,⟨EasternCensus.owner34,true,#[#[577714,577480,575432,577198,578963,580729,582777,584260],#[(-8545),(-6780),(-5014),(-3249),(-1483),282,2048,0],#[(-8545),(-7062),(-5014),1130,3178,1130,(-1766),0]],(-28),575714,2^60⟩),(⟨EasternCensus.owner38,false,(Array.replicate 6 #[(-2702),(-1930),(-1158),(-386),386,1158,1930,2702]),(-61),8484,2^60⟩,⟨EasternCensus.owner38,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-55),1536,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner41,false,#[#[164067,168163,164067,168163,164067,159971,164067,159971],#[(-164067),(-159971),(-164067),(-159971),(-164067),(-168163),(-164067),(-168163)],#[0,4096,0,73825,0,(-4096),0,(-4096)]],(-26),(-4096),2^60⟩,⟨EasternCensus.owner41,true,#[#[12288,0,(-12288),(-24576),(-36864),(-49152),(-61440),65218],#[61440,49152,36864,55711,12288,0,(-12288),(-24576)],#[(-209936),(-222224),(-234512),(-222246),(-259088),(-271376),(-283664),(-295952)]],(-12),(-218128),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-6181),(-4415),(-2649),(-883),883,2649,4415,6181]),(-49),6834,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[5778,(-6510),(-10606),(-22894),(-43374),33284,0,(-153966)],#[4096,0,(-12288),(-24576),(-45056),(-73728),(-110592),488]],(-2),(-2414),2^60⟩,⟨EasternCensus.owner61,true,#[#[458652,454556,458652,454556,442268,421788,454556,356252],#[(-46259),(-42163),(-46259),(-50355),(-62643),(-83123),(-111795),(-74787)]],(-4),412393,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-2702),(-1930),(-1158),(-386),386,1158,1930,2702]),(-35),2174,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-6566),(-4690),(-2814),(-938),938,2814,4690,6566]),(-35),1622,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-2702),(-1930),(-1158),(-386),386,1158,1930,2702]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-6566),(-4690),(-2814),(-938),938,2814,4690,6566]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-315794),(-120274),(-67813),0,(-119186),(-100754),(-94610),(-75776)],#[(-215442),(-147858),(-92562),635282,(-18834),0,18432,24576]],(-26),(-70034),2^60⟩,⟨EasternCensus.owner65,true,#[#[359494,287479,355063,453367,453367,484087,502519,508663],#[(-67584),0,228997,98304,160975,147456,153600,221184]],(-26),662263,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[10075,0,4601,(-3591),4601,12793,7290,15482],#[(-10881),(-2689),(-8192),0,51027,0,4601,(-3591)]],(-14),4601,2^60⟩,⟨EasternCensus.owner67,true,#[#[208631,216866,208631,200439,207571,215763,223955,224711],#[(-393768),(-393012),(-384820),(-376628),(-369497),(-377689),(-385881),(-365495)]],(-14),(-169058),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-109374),(-84798),(-72916),(-48340),(-36458),(-24576),0,22921],#[(-121256),(-96680),(-84798),9507,(-48340),(-36458),(-11882),0],#[(-84798),(-60222),(-48340),(-23764),(-11882),0,24576,36458]],(-28),(-76606),2^60⟩,⟨EasternCensus.owner68,true,#[#[0,(-8192),(-16384),(-23),9802,148657,(-32768),(-40960)],#[0,(-8192),(-16384),(-8192),(-16384),(-24576),(-32768),(-40960)],#[8192,0,(-8192),0,(-8192),(-16384),(-24576),(-32768)]],(-14),(-32768),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-3476),(-3476),(-2317),(-1159),0,0,1159,2317],#[56302,0,1159,2317,3476,3476,4634,67116],#[11094,(-3476),(-2317),9715,11260,0,1159,21908]],(-21),4095,2^60⟩,⟨EasternCensus.owner70,true,#[#[895143,897220,899281,902205,903364,904136,907061,908661],#[(-13076),(-12303),(-9379),(-7318),(-4855),(-4083),(-2924),0],#[(-10152),(-9379),(-6455),(-1159),(-1159),(-1159),0,19059]],(-21),893997,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-12288),0,24576,95377,36864,24576,0,(-36247)],#[(-12288),12288,24576,36864,135848,24576,0,(-36864)]],(-7),26112,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-83363),(-46499),(-21923),34330,30799,0,(-12288),(-36864)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-27229)]],(-21),(-35328),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-6153),(-4608),(-4608),(-4608),(-3836),(-2291),(-2291),(-2291)],#[30954,0,0,1545,2317,2317,2317,3862],#[(-57),(-2317),(-2317),(-2317),(-772),0,0,10756]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-8113),(-5288),(-3875),(-2463),0,2317,2317,5142],#[21862,(-4237),(-2825),0,2825,2825,5142,7967],#[540625,543450,546275,548738,548738,561004,552467,569836]],(-21),550375,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-34637),0,(-4654),(-4654),(-4654),(-29230),(-53806),(-29230)],#[(-556936),(-515601),(-491025),(-387546),(-411326),(-491025),(-515601),(-515601)]],(-19),(-517183),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-35560),(-49152),0,24576,24576,24576,0,11886],#[(-65981),(-75132),(-36462),74875,73109,0,(-24576),(-24576)]],(-21),3072,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-17960),(-7720),2520,9468,10240,20480,10240,0],#[0,(-10240),(-20480),(-10240),(-9468),(-2520),7720,17960]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-20480),(-10240),0,1457,(-419),9821,(-419),(-4401)],#[5857,1876,(-8364),1876,0,1457,11697,21937]],(-14),1456,2^60⟩),(⟨EasternCensus.owner76,false,#[#[257165,(-22528),(-45056),(-42236),(-41463),(-43511),(-20983),267979],#[101235,20983,43511,41463,42236,45828,22528,0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),0,(-22528),(-16472),(-16472),(-17748),10077,302539],#[65871,(-4780),17748,16472,16472,22528,0,22528]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[654722,638876,588570,609050,629530,650010,639649,660129],#[(-5407),15073,4712,25192,45672,66152,45672,0]],(-14),654722,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-71585),(-51105),(-71585),0,(-1876),(-11441),(-22905),(-2425)],#[(-57344),(-36864),(-48329),(-6804),0,11816,(-8664),11816]],(-14),(-59770),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-14264),(-33391),(-21103),(-8815),(-12288),0,(-12288),(-8857)],#[(-3431),0,(-12288),0,(-3473),8815,21103,12704]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner78,true,#[#[451675,463963,476251,463963,462310,501232,462310,472000],#[25441,35131,22843,41424,33478,21190,33478,45766]],(-14),497441,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[84858,55296,0,44684,3512,58808,77240,95672],#[(-850719),(-832287),(-776991),(-758559),(-773480),(-755048),(-773480),(-828776)]],(-14),(-755048),2^60⟩,⟨EasternCensus.owner79,true,#[#[0,(-18432),(-36864),(-55296),(-36864),(-18432),0,18432],#[0,18432,36864,55296,217873,55296,36864,18432]],(-14),18432,2^60⟩),(⟨EasternCensus.owner81,false,#[#[910219,881547,859791,831119,831891,854419,883091,911763],#[594350,623022,651694,674222,674994,646322,624567,595895]],(-14),1506113,2^60⟩,⟨EasternCensus.owner81,true,#[#[3531,25657,(-3015),(-23998),(-21535),1766,30438,249172],#[(-33514),(-30438),0,21535,23998,5297,(-25657),(-3531)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[176093,0,(-30720),(-60668),(-59895),(-29175),1545,186906],#[(-22060),(-1545),29175,59895,60668,30720,0,(-11246)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[893270,890820,860100,830925,833388,864880,895600,923253],#[529613,557265,589751,619478,621941,592765,562045,559596]],(-14),1452865,2^60⟩),(⟨EasternCensus.owner83,false,#[#[18851,2467,0,(-16384),20210,(-16384),(-18851),(-35235)],#[35235,18851,16384,0,36594,0,(-2467),(-18851)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-167888),(-151504),(-137997),(-95427),(-46275),(-29891),(-16384),0],#[(-121613),(-105229),(-91722),(-42570),0,16384,29891,46275]],(-14),(-121613),2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,258600,158076,1059013,188538,2048000,398526,1059018,167292,3118080,158076,1066592,1059012,1059015,1059013,1283004,181852,3325952,958372,579539,85425,4887552,1059012,1059012,866408,1618394,1059012,6974464,1059012,1059014,466723,356979,2124800,6773760,32768,416110,449315,4849664,32768,5152768,32768,1003365,1059020,372039,32768,7275520,188538,1059018,443468,1059020,32768,1059021,532402,4963328,1059012,1059012,32768,8881152,32768,1059012,1059022,1059014],#[0,0,1927951,0,1537670,1956860,2869853,0,0,1532808,887018,597257,599720,892315,1548503,2913724,1910464,885253,354048,131072,131072,359676,894633,1964227,1527297,596484,131072,0,0,131072,601265,0,1528841,597257,131072,0,0,131844,602037,1558052,1927796,887570,356364,131072,131072,361992,896949,0,0,1543185,891652,598802,601265,896948,1570447,0,0,2857206,1935162,1548482,1548483,0,2918591,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[],#[9],#[5,10],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 6809020421971639924
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2462⟩),(5,⟨1,1,772⟩,⟨1,1,1876⟩),(7,⟨1,1,772⟩,⟨1,1,0⟩),(9,⟨1,1,0⟩,⟨1,1,1766⟩),(11,⟨1,1,772⟩,⟨1,1,1876⟩),(13,⟨1,1,772⟩,⟨1,1,1876⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m15,m15,m15,m15,m15,m15,m15,m1,m15,m15,m15,m2,m15,m15,m15,m15,m15,m15,m15,m3,m15,m15,m15,m4,m15,m15,m15,m15,m15,m5,m15,m15,m15,m15,m16,m7,m15,m15,m15,m8,m15,m9,m15,m15,m15,m15,m15,m10,m15,m15,m15,m15,m15,m15,m15,m11,m15,m15,m15,m12,m15,m15,m15,m15]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 2462 #[0,(-8617),(-17234),(-25851),(-34468),(-43085),(-51702),(-60319)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 772 #[0,(-2702),(-5404),(-8106),(-10808),(-13510),(-16212),(-18914)]) (.straight 1 1876 #[0,(-6566),(-13132),(-19698),(-26264),(-32830),(-39396),(-45962)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-2012),(-4024),(-6036),(-8048),(-1918),4212,10343,16474,22605,28736,34866,40997,47128,53259]) (.tiny #[569169,568935,566887,568652,570418,572183,573949,575714,577480,575432,577198,578963,580729,582777,584260]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 772 #[0,(-2702),(-5404),(-8106),(-10808),(-13510),(-16212)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,4096,0,4096,0,(-4096),0,(-4096),0,(-4096),(-8192),(-4096),(-8192),(-4096),(-8192)]) (.straight 1 (-12288) #[0,12288,73728,(-136208)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 1766 #[0,(-6181),(-12362),(-18543),(-24724),(-30905),(-37086)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 772 #[0,(-2702),(-5404),(-8106),(-10808),(-13510)]) (.straight 1 1876 #[0,(-6566),(-13132),(-19698),(-26264),(-32830)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 772 #[0,(-2702),(-5404),(-8106),(-10808)]) (.straight 1 1876 #[0,(-6566),(-13132),(-19698),(-26264)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-230630),(-206054),(-194172),(-169596),(-157714),(-145832),(-121256),(-109374),(-84798),(-72916),(-61034),(-36458),(-24576),0,22921]) (.tiny #[0,(-8192),(-16384),(-24576),(-32768),(-24576),(-32768),(-40960),(-49152),(-57344),(-49152),(-57344),(-65536),(-73728),(-81920)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[52826,(-3476),(-3476),(-2317),(-1159),0,0,1158,2317,3475,3476,4634,5793,6951,69433]) (.tiny #[882067,882840,884917,886978,889902,891060,891833,894296,896357,899281,900053,901212,904136,905737,908661]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[24801,(-6153),(-6153),(-4608),(-4608),(-4608),(-3836),(-2291),(-2291),(-2291),(-1519),26,26,26,1571]) (.tiny #[13749,(-12350),(-10938),(-8113),(-6700),(-5288),(-2971),(-1920),(-508),2317,5142,5142,7459,10284,13109]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChart18c4402808
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2197481b38
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{4,6,7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,21,0,18,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-1302),(-930),(-558),(-186),186,558,930,1302]),(-95),(-232),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-1302),(-930),(-558),(-186),186,558,930,1302]),(-105),1628,2^60⟩),(⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-3738),(-2670),(-1602),(-534),534,1602,2670,3738]),(-44),(-2670),2^60⟩)),((⟨EasternCensus.owner33,false,(Array.replicate 7 #[(-12544),(-8960),(-5376),(-1792),1792,5376,8960,12544]),(-40),(-16128),2^60⟩,⟨EasternCensus.owner33,true,(Array.replicate 7 #[(-13979),(-9985),(-5991),(-1997),1997,5991,9985,13979]),(-36),(-25961),2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-162583),(-156439),(-147274),(-156043),(-156043),(-146878),(-140734),(-119356)],#[64264,73429,79573,128358,94882,104047,113212,119356],#[(-31014),(-21849),(-15705),134855,679,2727,1652,0]],(-18),(-90127),2^60⟩,⟨EasternCensus.owner34,true,#[#[0,(-2082),(-4130),(-2082),6158,(-2649),(-601),881],#[0,(-2048),(-566),1482,(-566),915,2963,915],#[(-2963),(-1482),566,(-1482),566,2048,0,6144]],(-28),(-1168),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner36,false,(Array.replicate 6 #[(-1302),(-930),(-558),(-186),186,558,930,1302]),(-57),4140,2^60⟩,⟨EasternCensus.owner36,true,(Array.replicate 6 #[(-3738),(-2670),(-1602),(-534),534,1602,2670,3738]),(-57),9012,2^60⟩),(⟨EasternCensus.owner41,false,#[#[123560,(-33373),(-27397),(-15109),(-10073),(-5036),0,5036],#[(-48482),(-43446),(-38410),(-25181),(-20145),(-15109),(-10073),(-5036)],#[0,5036,11013,23301,30218,34314,38410,43446]],(-26),(-5977),2^60⟩,⟨EasternCensus.owner41,true,#[#[47088,35832,23544,11256,0,(-11256),(-23544),142069],#[70632,58344,47088,35832,23544,11256,0,(-12288)],#[(-932007),(-944295),(-955551),(-966807),(-979095),(-991383),(-1002639),(-1014927)]],(-12),(-893111),2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-854),(-610),(-366),(-122),122,366,610,854]),(-49),2268,2^60⟩),(⟨EasternCensus.owner61,false,#[#[16707,4419,323,0,(-3212),(-61117),(-97981),0],#[(-9552),(-13648),(-25936),(-38224),(-58704),(-8282),(-124240),0]],(-2),(-5133),2^60⟩,⟨EasternCensus.owner61,true,#[#[32742,28646,67951,12288,0,0,(-49152),0],#[20523,8261,4165,48903,26936,(-32699),(-61371),0]],(-4),36907,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-3500),(-2500),(-1500),(-500),500,1500,2500,3500]),(-35),2060,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1729),(-1235),(-741),(-247),247,741,1235,1729]),(-35),2313,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-3500),(-2500),(-1500),(-500),500,1500,2500,3500]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1729),(-1235),(-741),(-247),247,741,1235,1729]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-239616),(-172032),(-116736),66928,(-43008),5482,(-18432),0],#[(-67584),0,295247,98304,129024,147456,165888,172032]],(-26),153600,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-584919),(-311139),(-285994),(-318717),(-339159),(-308439),(-290007),(-283863)],#[(-781068),(-993990),(-1274691),(-1089255),(-1151391),(-908906),(-1176387),(-1096515)]],(-26),(-1460250),2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-507334),(-515526),(-507334),(-515526),(-519110),(-510918),(-500268),(-489191)],#[(-1115411),(-1087403),(-1096569),(-1088377),(-1091960),(-1100152),(-1091960),(-1100152)]],(-14),(-1607487),2^60⟩,⟨EasternCensus.owner67,true,#[#[16853,16384,8192,0,3055,12832,21024,25303],#[(-8919),(-4640),5137,13329,73409,8192,0,5294]],(-14),16384,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-98304),(-73728),(-49152),(-24576),0,24576,49152,73728],#[98304,122880,147456,172032,257557,221184,245760,270336],#[(-24576),0,24576,49152,87799,98304,122880,147456]],(-28),303104,2^60⟩,⟨EasternCensus.owner68,true,#[#[32768,24576,16384,8192,0,(-8192),(-16384),(-24576)],#[32768,24576,16384,8192,0,(-8192),(-16384),(-24576)],#[8192,0,(-8192),(-16384),(-24576),(-32768),(-40960),(-49152)]],(-14),16384,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-8582),(-5212),(-4840),(-4468),(-4096),(-4096),(-354),18],#[42899,(-4114),(-3742),0,372,372,744,89797],#[6449,(-372),0,10813,4114,4114,4626,4858]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[362395,108724,109607,110223,110595,110595,112071,112443],#[(-1499),(-1499),(-883),0,1067,964,1336,84425],#[(-115656),(-115656),(-114691),(-113808),(-113192),(-113192),(-112820),(-72551)]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner71,false,#[#[23585,48161,61440,73728,91832,61440,36864,0],#[(-1554923),(-1541644),(-1517068),(-1504780),(-1435989),(-1517068),(-1541644),(-1578508)]],(-7),(-1479659),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,61440,73730,86018,86018,73730,49154],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-12286)]],(-21),62978,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-6107),(-5150),(-1883),(-1213),(-670),0,0,3810],#[0,(-20900),(-20230),(-16121),(-15749),(-15749),(-14793),(-14536)],#[(-184159),(-183489),(-179679),(-179009),(-179009),(-177796),(-177796),(-140932)]],(-21),(-195301),2^60⟩,⟨EasternCensus.owner72,true,#[#[49911,52332,53612,53612,54679,56246,56740,56740],#[(-39009),(-61348),(-60068),(-57647),(-58220),(-58220),(-56653),0],#[(-2634),(-1067),0,0,2134,3701,15385,33772]],(-21),0,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-643124),(-623215),(-678765),(-491066),(-703341),(-478907),(-591898),(-601433)],#[(-1318488),(-1269336),(-1244760),(-1068995),(-1148412),(-1142852),(-1130108),(-1167428)]],(-19),(-1843121),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-19273),(-24576),0,0,0,0,49152],#[(-106273),(-122880),(-73728),(-24576),28273,0,0,0]],(-21),3072,2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-9181),(-19852),(-9612),628,0,10240,20480,30720],#[(-10240),0,10240,20480,19852,30092,40332,30092]],(-14),20480,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-23282),(-15605),(-5365),(-14472),(-13527),(-3287),0,12270],#[(-33522),(-23282),(-19995),(-9755),(-8809),(-17917),(-7677),0]],(-14),(-23282),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[44204,21676,1019,(-9058),(-8686),0,22528,0],#[27806,(-39778),(-4114),(-8564),(-8192),0,(-38925),(-61453)]],(-14),(-17250),2^60⟩,⟨EasternCensus.owner76,true,#[#[0,28990,0,(-6815),(-5748),4329,26857,4329],#[44634,(-26857),9051,5748,6815,0,(-22528),0]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[17372,7149,(-13331),(-20480),0,(-19601),1428,21908],#[(-21030),0,20480,879,79517,14210,(-6270),(-16493)]],(-14),878,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-9098),11382,(-9098),(-20480),0,(-18481),1999,30448],#[(-826308),(-805828),(-785348),(-803830),(-783350),(-794732),(-815212),(-794732)]],(-14),(-803830),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[(-39883),(-58800),(-48524),(-36236),(-36864),(-24576),(-12288),0],#[(-58800),(-46512),(-34224),(-21936),(-22564),(-10276),0,(-12288)]],(-14),(-58800),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,779,26064,2648,3611,15899,27579,35552],#[(-673695),(-665723),(-654042),(-641754),(-640791),(-651210),(-638922),(-638143)]],(-14),(-638144),2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-14744),(-33176),(-88472),(-92160),(-73728),(-18432),0,28483],#[0,18432,73728,92160,110592,106904,88472,33176]],(-14),18432,2^60⟩,⟨EasternCensus.owner79,true,#[#[21664,(-4956),(-23388),(-22751),(-20860),0,18432,36864],#[(-41820),(-23388),(-2528),15904,187736,18432,0,(-18432)]],(-14),(-4956),2^60⟩)),((⟨EasternCensus.owner81,false,#[#[(-28672),0,(-28672),(-45056),(-44684),(-24558),852,6996],#[(-52052),(-45908),(-20498),(-372),0,(-16384),(-45056),(-5155)]],(-14),(-45056),2^60⟩,⟨EasternCensus.owner81,true,#[#[0,28672,5499,(-14993),(-13926),7347,33001,262052],#[(-49164),(-46927),(-21273),0,1067,(-19425),(-42598),(-10155)]],(-14),(-13926),2^60⟩),(⟨EasternCensus.owner82,false,#[#[224446,58558,27838,0,372,28690,59410,271343],#[(-163912),(-133192),(-102472),(-74153),(-73782),(-98358),(-132339),(-117014)]],(-14),(-73782),2^60⟩,⟨EasternCensus.owner82,true,#[#[18768,26635,(-1848),(-30532),(-29465),244,30964,235439],#[(-57777),(-30964),0,29465,30532,1848,(-26635),(-18768)]],(-14),0,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[97364,80980,65536,95612,0,(-3215),(-18648),(-35032)],#[0,(-16384),(-31817),(-35032),(-51416),(-100568),(-116012),(-132396)]],(-14),(-35032),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-31817),(-16384),0,49152,98304,114688,131072,147456],#[(-147456),(-131072),(-114688),(-65536),(-4711),0,16384,31817]],(-14),0,2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140660,257063,516096,335118,543744,2048000,396823,637619,166239,3118080,157023,335119,335119,998598,261775,1460393,238676,3325952,335119,570168,140679,4887552,422686,582184,788862,339302,184235,6974464,253878,1648785,464332,358864,575359,6773760,32768,335118,446924,4849664,32768,5152768,32768,990059,335119,298319,32768,7275520,185462,335120,335117,335120,32768,335118,530063,4963328,335118,366312,32768,8881152,32768,335118,335121,335120],#[0,0,1922968,1527236,1529741,1950875,2866383,0,0,1526901,889515,599492,600559,891363,1552206,2908249,1922668,889271,0,131072,131072,0,893600,1969152,1529752,598101,131072,0,0,131072,602430,0,1530124,598473,131072,0,0,131444,602802,1569136,1944804,893385,359832,131072,131444,361314,898081,0,0,1560772,895623,600344,601411,898221,1587243,0,0,2881642,1962141,1574133,1575574,0,3012937,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[],#[3],#[4],#[],#[3,6],#[],#[],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6809020421969280636
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,372⟩,⟨1,1,372⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,1068⟩),(5,⟨1,1,3584⟩,⟨1,1,3994⟩),(7,⟨1,1,372⟩,⟨1,1,1068⟩),(9,⟨1,1,0⟩,⟨1,1,244⟩),(11,⟨1,1,1000⟩,⟨1,1,494⟩),(13,⟨1,1,1000⟩,⟨1,1,494⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m17,m17,m17,m17,m18,m17,m19,m1,m17,m17,m17,m2,m17,m17,m17,m17,m17,m17,m17,m3,m17,m17,m17,m4,m17,m17,m17,m17,m17,m5,m17,m17,m17,m17,m20,m7,m17,m17,m17,m8,m17,m9,m17,m17,m17,m17,m17,m10,m17,m17,m17,m17,m17,m17,m17,m11,m17,m17,m17,m12,m17,m17,m17,m17]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 372 #[0,(-1302),(-2604),(-3906),(-5208),(-6510),(-7812),(-9114),(-10416),(-11718),(-13020),(-14322),(-15624),(-16926),(-18228)]) (.straight 1 372 #[0,(-1302),(-2604),(-3906),(-5208),(-6510),(-7812),(-9114),(-10416),(-11718),(-13020),(-14322),(-15624),(-16926),(-18228)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1068 #[0,(-3738),(-7476),(-11214),(-14952),(-18690),(-22428),(-26166)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 3584 #[0,(-12544),(-25088),(-37632),(-50176),(-62720),(-75264),(-87808)]) (.straight 1 3994 #[0,(-13979),(-27958),(-41937),(-55916),(-69895),(-83874),(-97853)]) rfl rfl rfl EasternCensus.covers33,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-98319),(-92175),(-83010),(-91779),(-91779),(-82614),(-76470),(-67305),(-61161),(-51996),(-45852),(-36687),(-27522),(-21378),0]) (.tiny #[0,(-2082),(-4130),(-6178),(-4696),(-2649),(-4697),(-3215),(-1167),(-3215),(-1734),314,(-1734),314,1796]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 372 #[0,(-1302),(-2604),(-3906),(-5208),(-6510),(-7812)]) (.straight 1 1068 #[0,(-3738),(-7476),(-11214),(-14952),(-18690),(-22428)]) rfl rfl rfl EasternCensus.covers36,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[75078,(-81855),(-76819),(-71783),(-65807),(-53519),(-48483),(-43446),(-38410),(-33374),(-20146),(-15109),(-10073),(-5037),0]) (.tiny #[117720,105432,94176,81888,69600,58344,47088,34800,22512,11256,(-1032),(-12288),(-23544),(-35832),129781]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 244 #[0,(-854),(-1708),(-2562),(-3416),(-4270),(-5124)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1000 #[0,(-3500),(-7000),(-10500),(-14000),(-17500)]) (.straight 1 494 #[0,(-1729),(-3458),(-5187),(-6916),(-8645)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1000 #[0,(-3500),(-7000),(-10500),(-14000)]) (.straight 1 494 #[0,(-1729),(-3458),(-5187),(-6916)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.straight 1 24576 #[0,(-98304),0,(-24576)]) (.straight 1 (-8192) #[0,32768,65536,73728]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[34317,(-12696),(-12324),(-8954),(-8582),(-8210),(-8210),(-7838),(-4096),(-3724),(-3724),(-3352),390,762,89815]) (.tiny #[360896,107225,107225,107841,108724,109096,109096,109712,110595,111559,111559,111931,113407,113779,196868]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[(-6107),(-27007),(-26337),(-25380),(-22113),(-21856),(-20900),(-20900),(-20230),(-16420),(-15749),(-15749),(-14793),(-14536),(-10726)]) (.tiny #[10902,(-11437),(-10157),(-7736),(-8309),(-8309),(-6742),(-4608),(-4608),(-3541),(-1974),(-1480),(-1480),87,56740]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart2197481b38
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte25c1bb593
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{6,7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,18,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner3,false,(Array.replicate 21 #[(-343),(-245),(-147),(-49),49,147,245,343]),(-140),(-343),2^60⟩,⟨EasternCensus.owner3,true,(Array.replicate 21 #[70,50,30,10,(-10),(-30),(-50),(-70)]),(-142),50,2^60⟩),(⟨EasternCensus.owner4,false,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-95),512,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-700),(-500),(-300),(-100),100,300,500,700]),(-105),1112,2^60⟩)),((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-4956),(-3540),(-2124),(-708),708,2124,3540,4956]),(-44),(-3540),2^60⟩),(⟨EasternCensus.owner31,false,(Array.replicate 8 #[0,0,0,0,0,0,0,0]),(-44),0,2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-3276),(-2340),(-1404),(-468),468,1404,2340,3276]),(-46),(-4680),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[(-20750),(-17611),(-15563),(-12423),(-9284),(-6144),0,5930],#[715055,718194,724124,730268,733408,736547,739687,742826],#[(-19444),(-13300),(-7156),(-4231),0,2048,5188,7236]],(-18),706727,2^60⟩,⟨EasternCensus.owner34,true,#[#[7347,6647,4599,6647,6224,8272,10320,9898],#[(-7347),(-5299),(-5721),(-3673),(-1625),(-2048),0,(-2048)],#[0,(-423),1625,3673,3251,5299,3251,5299]],(-28),7849,2^60⟩),(⟨EasternCensus.owner36,false,(Array.replicate 6 #[(-13755),(-9825),(-5895),(-1965),1965,5895,9825,13755]),(-57),29046,2^60⟩,⟨EasternCensus.owner36,true,(Array.replicate 6 #[(-10458),(-7470),(-4482),(-1494),1494,4482,7470,10458]),(-57),22452,2^60⟩)),((⟨EasternCensus.owner41,false,#[#[921460,925556,929652,978968,946036,950132,954228,958324],#[(-921460),(-917364),(-913268),(-863951),(-896884),(-892788),(-888692),(-884596)],#[748897,752993,757089,769377,823716,777569,781665,785761]],(-26),818529,2^60⟩,⟨EasternCensus.owner41,true,#[#[0,(-5027),(-10053),(-15080),1311,(-25133),(-30160),(-35187)],#[0,(-5027),(-10053),(-15080),(-20107),(-25133),(-30160),(-35187)],#[8749,3723,(-1304),0,(-4096),(-16384),(-21411),(-26437)]],(-12),(-22342),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-11333),(-8095),(-4857),(-1619),1619,4857,8095,11333]),(-35),(-11416),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-3276),(-2340),(-1404),(-468),468,1404,2340,3276]),(-49),4344,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner61,false,#[#[77824,65536,61440,49152,49053,0,(-36864),(-81920)],#[77824,73728,61440,49152,28672,0,(-36864),28502]],(-2),143360,2^60⟩,⟨EasternCensus.owner61,true,#[#[0,(-21039),(-26172),(-38460),(-50748),(-71228),(-6002),24982],#[17420,5132,0,14387,(-5137),(-53807),(-82479),(-119343)]],(-4),(-16944),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-11333),(-8095),(-4857),(-1619),1619,4857,8095,11333]),(-35),941,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-3276),(-2340),(-1404),(-468),468,1404,2340,3276]),(-35),2092,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-11333),(-8095),(-4857),(-1619),1619,4857,8095,11333]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-3276),(-2340),(-1404),(-468),468,1404,2340,3276]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[0,67584,244336,310353,196608,215040,221184,227328],#[(-331578),263725,(-208698),555481,0,231309,(-110394),(-104250)]],(-26),116934,2^60⟩,⟨EasternCensus.owner65,true,#[#[973041,909062,1116817,1071850,1038086,1068806,1087238,1093382],#[(-122880),346276,0,43008,179347,92160,98304,129024]],(-26),1191686,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[1806,(-6386),1806,0,0,8192,32768,51257],#[512526,537102,545294,622890,613095,551680,629626,551680]],(-14),553486,2^60⟩,⟨EasternCensus.owner67,true,#[#[2587,0,(-8192),(-16384),(-9225),9647,17839,26031],#[(-34223),(-26031),(-7159),1033,59732,0,(-8192),(-10779)]],(-14),(-8192),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-24576),0,24576,49152,73728,98304,122880,147456],#[(-122880),(-98304),(-73728),(-49152),(-24576),0,24576,49152],#[(-147456),(-122880),(-98304),(-57344),(-32768),(-24576),0,24576]],(-28),32768,2^60⟩,⟨EasternCensus.owner68,true,#[#[16384,8192,0,(-8192),(-16384),(-24576),(-32768),(-40960)],#[57344,49152,40960,32768,24576,16384,8192,0],#[0,(-8192),(-16384),(-24576),(-32768),(-40960),(-49152),(-57344)]],(-14),16384,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-1518676),(-1517260),(-1511214),(-1501500),(-1503638),(-1503638),(-1495683),(-1494219)],#[(-16502),(-16502),(-10882),(-4837),(-907),(-1463),0,90193],#[1517662,1501005,1507118,1516044,1516044,1516044,1518000,1567113]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-7051),(-4219),(-3437),(-604),(-604),(-2542),465,1247],#[(-3230),(-5168),(-2335),(-1554),1454,1938,0,80519],#[11647,(-3007),0,782,3769,3614,1676,41648]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner71,false,#[#[0,24576,49152,103672,61440,49152,24576,(-1679)],#[12288,36864,61440,184952,73728,61440,36864,0]],(-7),75264,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-113224),(-76360),(-51784),0,23,(-44517),(-56805),(-81381)],#[0,36864,61440,242210,73728,61440,36864,31843]],(-21),(-6117),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[9434,12622,15417,17655,22041,25131,25131,88543],#[(-25354),(-25354),(-22263),(-3930),0,(-12845),(-9656),53756],#[(-16895),(-12608),(-7476),(-4386),(-4386),0,3090,31241]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[5989,7663,8868,9251,12239,13445,13445,13926],#[8514,(-8770),(-7663),(-4675),(-1468),(-4193),(-2988),0],#[1455277,1459363,1459470,1459853,1461526,1462939,1464046,1485278]],(-21),1469135,2^60⟩),(⟨EasternCensus.owner74,false,#[#[944305,993457,1018033,1149969,993457,944305,993457,1018033],#[(-73728),(-24576),0,221270,73728,73728,49152,0]],(-19),1021105,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),9792,(-24576),0,0,0,(-24576),(-7889)],#[(-122880),(-49152),0,98148,97211,41263,16687,16687]],(-21),19759,2^60⟩)),((⟨EasternCensus.owner75,false,#[#[0,(-21771),(-11531),(-1291),(-4628),5612,15852,26092],#[(-20480),(-10240),0,18105,6903,17143,27383,19948]],(-14),5612,2^60⟩,⟨EasternCensus.owner75,true,#[#[2678,0,13552,0,2271,15015,24769,27660],#[(-17420),(-14529),(-2271),7969,10240,0,10240,7562]],(-14),10240,2^60⟩),(⟨EasternCensus.owner76,false,#[#[92241,114769,92241,89834,93764,100492,126587,100492],#[(-47446),(-123020),(-91617),(-93764),(-89834),(-92241),(-114769),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),2955,(-22528),(-25090),(-23674),(-16746),8836,(-16746)],#[72942,(-5782),23638,23674,25090,27107,0,22528]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[(-76287),(-55807),(-76287),(-96767),(-7382),(-24322),0,20480],#[(-76287),(-51965),(-31485),20480,40960,20480,0,20480]],(-14),(-55807),2^60⟩,⟨EasternCensus.owner77,true,#[#[66293,0,20480,0,20480,40960,61440,81920],#[751899,772379,792859,813339,833819,813339,833819,913644]],(-14),833819,2^60⟩),(⟨EasternCensus.owner78,false,#[#[5879,4164,12288,0,(-3337),8951,21239,31972],#[0,10733,23021,45222,31972,19684,27807,40428]],(-14),31971,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-24982),(-37270),(-24982),(-32249),(-29978),(-17690),(-12288),0],#[(-12288),0,5402,21154,22009,12694,24982,12694]],(-14),(-12288),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[76526,55296,0,18432,0,55296,74358,101994],#[0,19062,74358,92790,74358,92790,226636,19062]],(-14),92790,2^60⟩,⟨EasternCensus.owner79,true,#[#[1113129,1094697,1076265,1071035,1071771,1090203,1108635,1097207],#[(-20942),(-32371),(-13939),4493,175468,0,(-18432),(-36864)]],(-14),1076264,2^60⟩),(⟨EasternCensus.owner81,false,#[#[0,28672,0,(-18007),(-14077),10336,39008,276775],#[2817,0,30557,53085,57014,39975,10336,51377]],(-14),39007,2^60⟩,⟨EasternCensus.owner81,true,#[#[19655,48327,28672,0,3007,25535,54207,49212],#[(-49212),(-54207),(-25535),(-3007),0,(-28672),(-48327),(-17673)]],(-14),0,2^60⟩)))
def axisTuples6:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[(-1296525),(-1470782),(-1501502),(-1526734),(-1522804),(-1491167),(-1460447),(-1438688)],#[1438688,1460447,1492084,1522804,1526734,1501502,1470782,1487248]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[177146,0,(-27341),(-57599),(-54592),(-23872),5881,25461],#[(-25461),(-5881),23872,54592,57599,27341,0,6078]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-7466),0,(-16384),(-15685),(-32069),(-81221),(-97141),(-113525)],#[16384,0,(-15920),5423,(-81456),(-80757),(-97141),(-89675)]],(-14),(-97141),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-119258),(-102874),(-86490),(-70106),0,(-4570),11814,4812],#[(-91301),(-98304),(-81920),(-16771),(-16384),0,16384,32768]],(-14),(-86490),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114845,140388,266770,156852,487537,543744,2048000,402313,663951,170925,3118080,161709,1965854,847065,1965846,(-1348594),1965847,221672,3325952,1965847,588965,222227,4887552,468890,588195,1965847,1421208,239629,6974464,(-1290801),340241,471945,359048,576754,6773760,32768,396289,454537,4849664,32768,5152768,32768,993930,1965851,242884,32768,7275520,195621,1965849,1965848,1051779,32768,1965847,536319,4963328,1965847,421179,32768,8881152,32768,1965848,1612901,1965847],#[0,0,1915217,1525013,1526888,1929505,2851570,0,0,1528411,876080,589375,590771,879489,1548031,2884399,1918460,878182,0,131072,131072,350934,883863,1959768,1532349,589412,131072,0,0,131272,595292,0,1532348,593440,131072,0,0,131272,599222,1563745,1941979,887896,357840,131072,131072,360648,893576,0,0,1563663,892270,598118,601106,896482,1587258,0,0,2885183,1972240,1573147,1576335,0,2947856,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank20,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank24,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank28,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),bank30,(Tariff.axes axisTuples6.1.1 axisTuples6.1.2),(Tariff.axes axisTuples6.2.1 axisTuples6.2.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[],#[],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[5,7],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073707454463,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6809020421971377788
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,98⟩,⟨1,1,(-20)⟩),(3,⟨1,1,0⟩,⟨1,1,200⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,1416⟩),(5,⟨1,1,0⟩,⟨1,1,936⟩),(7,⟨1,1,3930⟩,⟨1,1,2988⟩),(9,⟨1,1,3238⟩,⟨1,1,936⟩),(11,⟨1,1,3238⟩,⟨1,1,936⟩),(13,⟨1,1,3238⟩,⟨1,1,936⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → (i=4 → s≠21) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have blocked4:∀s:Cell,s≠21 → chart.extra 4 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → i≠4 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34 h4
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq4:i=4
 · subst i; exact blocked4 s (h4 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34 eq4) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m21,m21,m21,m21,m17,m21,m19,m1,m21,m21,m21,m2,m21,m21,m21,m21,m21,m21,m21,m3,m21,m21,m21,m4,m21,m21,m21,m21,m21,m5,m21,m21,m21,m21,m22,m7,m21,m21,m21,m8,m21,m9,m21,m21,m21,m21,m21,m10,m21,m21,m21,m21,m21,m21,m21,m11,m21,m21,m21,m12,m21,m21,m21,m21]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 98 #[0,(-343),(-686),(-1029),(-1372),(-1715),(-2058),(-2401),(-2744),(-3087),(-3430),(-3773),(-4116),(-4459),(-4802),(-5145),(-5488),(-5831),(-6174),(-6517),(-6860),(-7203)]) (.straight 1 (-20) #[0,70,140,210,280,350,420,490,560,630,700,770,840,910,980,1050,1120,1190,1260,1330,1400,1470]) rfl rfl rfl EasternCensus.covers3,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.straight 1 200 #[0,(-700),(-1400),(-2100),(-2800),(-3500),(-4200),(-4900),(-5600),(-6300),(-7000),(-7700),(-8400),(-9100),(-9800)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1416 #[0,(-4956),(-9912),(-14868),(-19824),(-24780),(-29736),(-34692)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0]) (.straight 1 936 #[0,(-3276),(-6552),(-9828),(-13104),(-16380),(-19656),(-22932),(-26208)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[694305,697444,699492,702631,705771,708910,712050,717980,724124,727263,730403,733542,736682,742826,748756]) (.tiny #[0,(-700),(-2748),(-700),(-1123),925,503,2551,4599,2551,4599,4176,6224,8272,7850]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 3930 #[0,(-13755),(-27510),(-41265),(-55020),(-68775),(-82530)]) (.straight 1 2988 #[0,(-10458),(-20916),(-31374),(-41832),(-52290),(-62748)]) rfl rfl rfl EasternCensus.covers36,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[0,4096,8192,12288,16384,28672,32768,36864,40960,45056,57344,61440,65536,69632,73728]) (.tiny #[0,(-5027),(-10054),(-15080),(-20107),(-25134),(-30160),(-35187),(-40214),(-45240),(-50267),(-55294),(-60320),(-65347),(-70374)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 3238 #[0,(-11333),(-22666),(-33999),(-45332),(-56665),(-67998)]) (.straight 1 936 #[0,(-3276),(-6552),(-9828),(-13104),(-16380),(-19656)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 3238 #[0,(-11333),(-22666),(-33999),(-45332),(-56665)]) (.straight 1 936 #[0,(-3276),(-6552),(-9828),(-13104),(-16380)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 3238 #[0,(-11333),(-22666),(-33999),(-45332)]) (.straight 1 936 #[0,(-3276),(-6552),(-9828),(-13104)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.2.1 axisTuples3.1.2.2 (.straight 1 24576 #[0,(-24576),(-147456),(-294912)]) (.straight 1 (-8192) #[0,16384,73728,73728]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[(-1535178),(-1535178),(-1533762),(-1528142),(-1522097),(-1520140),(-1520140),(-1517260),(-1511214),(-1505101),(-1505101),(-1503638),(-1495683),(-1494219),(-1404026)]) (.tiny #[(-10281),(-12219),(-9387),(-8605),(-5773),(-5772),(-7710),(-4877),(-4096),(-1089),(-604),(-2542),465,1247,81766]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[(-15920),(-15920),(-12829),(-9937),(-7699),(-4608),(-223),(-223),2868,7999,12286,12286,15475,78887,142299]) (.tiny #[14503,(-2781),(-1674),0,481,1588,3001,4675,5058,6263,9251,9252,9733,10938,13926]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples6.1.1 axisTuples6.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.2.1 axisTuples6.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharte25c1bb593
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4c46292a50
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{6,7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,38,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-196),(-140),(-84),(-28),28,84,140,196]),(-95),400,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-196),(-140),(-84),(-28),28,84,140,196]),(-105),680,2^60⟩),(⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-6027),(-4305),(-2583),(-861),861,2583,4305,6027]),(-44),(-4305),2^60⟩)),((⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-5572),(-3980),(-2388),(-796),796,2388,3980,5572]),(-44),(-9552),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-6160),(-4400),(-2640),(-880),880,2640,4400,6160]),(-46),(-8800),2^60⟩),(⟨EasternCensus.owner34,false,#[#[494520,496111,497702,499293,500885,502476,508620,510668],#[(-1591),0,1591,7735,9783,15927,17518,19110],#[(-12288),(-6144),0,2048,2726,678,2269,3860]],(-18),499971,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-7708),(-6198),(-8246),(-6735),0,(-3714),(-1666),(-155)],#[7708,9219,10730,12778,13751,15799,17309,15261],#[(-8595),(-10676),(-4532),0,2048,0,(-6144),(-4096)]],(-28),2919,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner36,false,(Array.replicate 6 #[(-3745),(-2675),(-1605),(-535),535,1605,2675,3745]),(-53),6886,2^60⟩,⟨EasternCensus.owner36,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩),(⟨EasternCensus.owner41,false,#[#[401672,405768,409864,446240,418056,422152,426248,430344],#[(-401672),(-397576),(-393480),(-324335),(-385288),(-381192),(-377096),(-373000)],#[(-20480),(-16384),(-10038),(-8192),2211,0,4096,8192]],(-26),32768,2^60⟩,⟨EasternCensus.owner41,true,#[#[12288,0,(-12288),(-24576),(-36864),(-49152),(-61440),(-73728)],#[159744,147456,135168,122880,110592,98304,86016,73728],#[0,(-12288),(-24576),(-36864),(-49152),(-61440),(-73728),(-86016)]],(-12),90112,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-4767),(-3405),(-2043),(-681),681,2043,3405,4767]),(-49),5622,2^60⟩),(⟨EasternCensus.owner61,false,#[#[272719,275194,271098,258810,253541,209658,172794,292003],#[63061,65536,61440,49152,28672,0,(-36864),46980]],(-2),338255,2^60⟩,⟨EasternCensus.owner61,true,#[#[116829,98304,102400,98304,96601,135999,36864,0],#[(-47972),(-43876),(-47972),0,(-78785),(-99265),(-127937),(-164801)]],(-4),54428,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5572),(-3980),(-2388),(-796),796,2388,3980,5572]),(-35),1764,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-6160),(-4400),(-2640),(-880),880,2640,4400,6160]),(-35),1680,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5572),(-3980),(-2388),(-796),796,2388,3980,5572]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-6160),(-4400),(-2640),(-880),880,2640,4400,6160]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[165318,0,55296,248792,129024,147456,153600,186524],#[0,(-637139),(-581843),160673,(-505911),(-158872),(-456759),(-450615)]],(-26),(-297015),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-276480),(-196608),(-129024),(-73728),(-30720),0,18432,24576],#[(-122880),276247,0,43008,118288,92160,98304,178176]],(-26),122880,2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-786),(-10701),(-2509),0,(-8192),0,8192,16384],#[(-8192),0,8192,87776,8192,10701,18893,10701]],(-14),8192,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-13741),(-7753),(-15945),(-33611),(-17608),(-8192),0,1048],#[(-8461),(-7753),1663,78806,25858,17666,0,5987]],(-14),(-7754),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-103048),(-78472),(-63812),(-39236),(-14660),0,24576,39236],#[(-181520),(-156944),(-142284),(-117708),(-93132),(-78472),(-53896),(-39236)],#[(-63812),(-39236),(-24576),0,24576,39236,63812,78472]],(-28),(-70280),2^60⟩,⟨EasternCensus.owner68,true,#[#[25793,19619,15695,29417,7848,3924,0,(-3924)],#[(-25793),(-31967),(-38140),(-3189),(-41720),(-49912),(-53836),(-57759)],#[(-273739),(-277663),(-283837),(-279225),(-287417),(-295609),(-301782),(-307956)]],(-14),(-307957),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-647834),(-645907),(-643520),(-640965),(-640338),(-640505),(-636024),(-635564)],#[678096,623294,625681,628067,630622,630622,631082,635564],#[523766,523766,526321,548110,544376,531094,531722,552075]],(-21),517978,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-7552),(-4892),(-4096),(-348),448,448,3904,4980],#[(-12544),(-12544),(-8796),(-8000),(-4544),(-4544),(-3468),0],#[0,0,3468,4544,21954,8000,8796,24236]],(-21),0,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-7608),16641,38591,50879,50879,38591,14015,0],#[(-179028),(-157077),(-132829),21056,(-4142),(-132829),0,(-194269)]],(-7),(-126613),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-112656),(-75792),(-51216),0,(-612),(-40737),(-53025),(-77601)],#[(-243727),(-206863),(-120773),(-169999),0,(-182287),(-206863),(-208672)]],(-21),(-246064),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-578680),(-576548),(-576548),(-576157),(-571606),(-570891),(-570891),(-569084)],#[595030,566283,566998,571549,571940,571940,574072,625453],#[(-5656),(-2522),(-390),3734,0,4551,5266,22653]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-10337),(-8050),(-6328),(-6085),(-3798),(-1050),0,454],#[23469,(-6085),(-4009),(-56),0,243,2990,5277],#[467576,470324,472611,472854,474576,476863,483115,491813]],(-21),471376,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[16332,27100,(-15174),164689,9402,165295,0,38869],#[(-661743),(-612591),(-573722),(-549146),(-489998),(-558548),(-558548),(-533972)]],(-19),(-546074),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-11234),(-24576),0,0,(-21889),2687,27263],#[(-48651),(-121784),(-73728),(-49152),(-24576),0,0,(-21889)]],(-21),(-18817),2^60⟩),(⟨EasternCensus.owner75,false,#[#[0,(-10240),0,(-2392),(-7661),2579,12819,19284],#[(-19284),(-12819),(-2579),17668,2392,0,10240,0]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-7008),3232,(-7008),(-8711),1529,2074,12314],#[(-21025),(-10785),(-10240),0,(-1703),(-11943),(-1703),(-8711)]],(-14),(-8711),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[271751,0,(-27118),(-26843),(-26216),(-24074),(-1546),(-24074)],#[72099,(-3044),19484,21625,22696,22528,0,(-27118)]],(-14),(-4591),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-1722),24953,(-1722),(-1722),0,2309,24837,2309],#[0,(-26559),(-4031),(-1722),0,4013,(-22528),0]],(-14),(-1722),2^60⟩),(⟨EasternCensus.owner77,false,#[#[16184,7986,(-86816),5269,0,(-12214),8266,35403],#[(-20480),0,20480,71448,74603,95083,74603,13163]],(-14),8266,2^60⟩,⟨EasternCensus.owner77,true,#[#[575170,496561,476081,559638,558001,542471,562951,583431],#[(-208988),(-188508),(-168028),(-183558),(-104754),(-101638),(-122118),(-67790)]],(-14),374443,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[(-9370),(-20641),(-19307),(-7019),(-12288),0,(-4096),8192],#[(-49178),(-36890),(-40986),(-28698),(-33968),(-21680),(-20346),(-17280)]],(-14),(-40987),2^60⟩,⟨EasternCensus.owner78,true,#[#[2246,13727,11943,(-345),0,12288,2272,14560],#[(-12314),(-26),(-10042),2246,2591,(-9697),(-11481),0]],(-14),2246,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-10692),(-29124),(-80736),(-37783),(-41517),(-18432),0,19340],#[(-59949),(-41517),(-18432),0,20787,39219,20787,(-30825)]],(-14),(-41517),2^60⟩,⟨EasternCensus.owner79,true,#[#[206658,188226,169794,171370,152938,181811,200243,181811],#[(-10441),(-28873),0,173408,0,1576,(-16856),(-35288)]],(-14),171370,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[807311,833902,805230,784814,785885,814557,837482,836011],#[(-2110),(-3580),19345,48017,49087,28672,0,26591]],(-14),833901,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-25575),(-4031),(-32703),(-53487),(-51229),(-28672),0,218152],#[(-31977),(-32924),(-4252),18305,20563,0,(-28893),(-7349)]],(-14),(-32924),2^60⟩),(⟨EasternCensus.owner82,false,#[#[28705,30691,0,(-28607),(-22493),8227,34300,57406],#[(-57406),(-34300),(-8227),22493,28607,0,(-30691),(-28705)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[785799,777722,751826,723071,725358,756078,786798,975329],#[(-31719),(-999),29721,60441,62728,33973,8077,0]],(-14),785799,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[16384,32768,16384,0,(-49152),(-32768),(-49152),(-65536)],#[32768,16384,0,48664,0,(-49152),(-65536),(-49152)]],(-14),(-32768),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-35018),(-16384),0,44307,93459,109843,126227,109843],#[(-109843),(-126227),(-109843),(-60691),(-16384),0,18634,35018]],(-14),0,2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140344,260380,158860,983824,785408,2048000,401875,983821,168076,3118080,158860,825124,824617,1362422,(-484464),1261928,(-390459),3325952,990012,580190,121279,4887552,983825,603409,983822,1007335,983824,6974464,983824,983827,468128,983825,582046,6773760,32768,983825,450720,4849664,32768,5152768,32768,983825,1450514,331227,32768,7275520,189195,983827,983825,983827,32768,1471295,531293,4963328,983823,431126,32768,8881152,32768,469195,983830,983829],#[0,0,1922928,1531151,1532929,1943303,2862703,0,0,1531699,884050,595847,597569,888304,1545902,2892510,1920972,882688,352944,131072,131072,357488,891764,1957660,1535263,595679,131072,0,0,131072,599711,0,1531585,596750,131072,0,0,131296,0,1556219,1939528,887630,356984,131072,131128,362264,896708,0,0,1556202,891838,598891,601178,896540,1576783,0,0,2869489,1951632,1561578,1561635,0,2998356,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6809020147093732988
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,56⟩,⟨1,1,56⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,1722⟩),(5,⟨1,1,1592⟩,⟨1,1,1760⟩),(7,⟨1,1,1070⟩,⟨1,1,0⟩),(9,⟨1,1,0⟩,⟨1,1,1362⟩),(11,⟨1,1,1592⟩,⟨1,1,1760⟩),(13,⟨1,1,1592⟩,⟨1,1,1760⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m23,m23,m23,m23,m23,m23,m24,m1,m23,m23,m23,m2,m23,m23,m23,m23,m23,m23,m23,m3,m23,m23,m23,m4,m23,m23,m23,m23,m23,m5,m23,m23,m23,m23,m25,m7,m23,m23,m23,m8,m23,m9,m23,m23,m23,m23,m23,m10,m23,m23,m23,m23,m23,m23,m23,m11,m23,m23,m23,m12,m23,m23,m23,m23]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 56 #[0,(-196),(-392),(-588),(-784),(-980),(-1176),(-1372),(-1568),(-1764),(-1960),(-2156),(-2352),(-2548),(-2744)]) (.straight 1 56 #[0,(-196),(-392),(-588),(-784),(-980),(-1176),(-1372),(-1568),(-1764),(-1960),(-2156),(-2352),(-2548),(-2744)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1722 #[0,(-6027),(-12054),(-18081),(-24108),(-30135),(-36162),(-42189)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1592 #[0,(-5572),(-11144),(-16716),(-22288),(-27860),(-33432),(-39004),(-44576)]) (.straight 1 1760 #[0,(-6160),(-12320),(-18480),(-24640),(-30800),(-36960),(-43120),(-49280)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[492929,494520,496111,497702,499293,500884,502476,504067,510211,512259,518403,519994,521586,527730,529778]) (.tiny #[0,1510,(-538),973,2484,3994,5505,7016,9063,7015,8526,13595,11547,13595,15106]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 1070 #[0,(-3745),(-7490),(-11235),(-14980),(-18725),(-22470)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers36,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 4096 #[0,401672,0,(-20480)]) (.straight 1 (-12288) #[0,12288,172032,172032]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 1362 #[0,(-4767),(-9534),(-14301),(-19068),(-23835),(-28602)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1592 #[0,(-5572),(-11144),(-16716),(-22288),(-27860)]) (.straight 1 1760 #[0,(-6160),(-12320),(-18480),(-24640),(-30800)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1592 #[0,(-5572),(-11144),(-16716),(-22288)]) (.straight 1 1760 #[0,(-6160),(-12320),(-18480),(-24640)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-284568),(-259992),(-245332),(-220756),(-206096),(-181520),(-156944),(-142284),(-117708),(-103048),(-78472),(-53896),(-39236),(-14660),0]) (.tiny #[0,(-6174),(-12348),(-18521),(-22445),(-24119),(-30293),(-34217),(-38141),(-42064),(-45988),(-49912),(-53836),(-57760),(-61683)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[30262,(-24540),(-22613),(-20226),(-17840),(-17212),(-17211),(-14825),(-12438),(-9883),(-9883),(-9423),(-4942),(-4482),0]) (.tiny #[(-20096),(-20096),(-17436),(-16640),(-12892),(-12096),(-12096),(-8640),(-7564),(-4096),(-4096),(-3020),436,1512,4980]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[16350,(-12397),(-11682),(-10265),(-9874),(-9159),(-4608),(-4608),(-4217),(-2086),1049,1049,2856,4988,56369]) (.tiny #[13132,(-16422),(-14346),(-12413),(-12170),(-10094),(-7807),(-6085),(-5842),(-3555),(-808),243,697,3444,5731]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart4c46292a50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd509bfcc0
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{6,7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,51,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-1771),(-1265),(-759),(-253),253,759,1265,1771]),(-44),(-1265),2^60⟩),(⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-3493),(-2495),(-1497),(-499),499,1497,2495,3493]),(-44),(-5988),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-5243),(-3745),(-2247),(-749),749,2247,3745,5243]),(-46),(-7490),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-14664),(-13678),(-11630),(-9801),(-7973),(-6144),0,20598],#[(-6144),0,6144,26742,39326,34715,36543,38372],#[(-25966),(-19822),(-13678),(-7534),113590,658,(-1390),0]],(-18),(-17774),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-4052),(-2004),(-4052),(-2004),0,(-3649),(-1601),403],#[4052,6100,8103,10151,8103,8506,10554,8506],#[0,(-15072),(-10574),(-8526),(-6478),(-8526),(-14670),(-10108)]],(-28),(-8168),2^60⟩),(⟨EasternCensus.owner36,false,(Array.replicate 6 #[595,425,255,85,(-85),(-255),(-425),(-595)]),(-49),856,2^60⟩,⟨EasternCensus.owner36,true,(Array.replicate 6 #[(-5243),(-3745),(-2247),(-749),749,2247,3745,5243]),(-55),10524,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner41,false,#[#[129528,(-5544),(-1448),(-4096),0,(-4096),0,(-4096)],#[(-5544),(-1448),(-5544),0,4096,0,4096,0],#[(-106450),(-102354),(-106450),0,(-96810),(-100906),(-96810),(-100906)]],(-26),(-106450),2^60⟩,⟨EasternCensus.owner41,true,#[#[1248,(-11040),(-23328),(-35616),(-47904),(-60192),(-72480),49152],#[36864,24576,12288,0,(-12288),(-24576),(-36864),(-49152)],#[109722,97434,85146,72858,60570,48282,35994,23706]],(-12),65914,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-735),(-525),(-315),(-105),105,315,525,735]),(-49),2166,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[608286,604190,600094,587806,586809,538654,501790,637071],#[4096,0,(-4096),(-16384),41837,(-65536),(-102400),(-147456)]],(-2),608286,2^60⟩,⟨EasternCensus.owner61,true,#[#[22531,7984,0,(-4096),(-4096),(-36864),15476,(-102400)],#[337419,333323,325339,333206,298504,278024,249352,212488]],(-4),337419,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6398),(-4570),(-2742),(-914),914,2742,4570,6398]),(-35),1646,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-2338),(-1670),(-1002),(-334),334,1002,1670,2338]),(-35),2226,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6398),(-4570),(-2742),(-914),914,2742,4570,6398]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-2338),(-1670),(-1002),(-334),334,1002,1670,2338]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-240911),(-173327),0,76212,(-44303),(-25871),(-19727),(-13583)],#[(-580150),(-512566),(-457270),(-414262),(-314416),(-60595),(-358966),(-352822)]],(-26),(-372549),2^60⟩,⟨EasternCensus.owner65,true,#[#[456742,392136,447432,490440,573842,564168,582600,588744],#[0,67584,122880,314294,196608,215040,221184,264192]],(-26),809928,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[24103,15911,8192,0,3866,24808,33000,52382],#[(-247771),(-239579),(-218638),(-148734),(-206579),(-214771),(-222490),(-230682)]],(-14),(-206580),2^60⟩,⟨EasternCensus.owner67,true,#[#[1717,(-10688),(-18880),(-31355),(-23163),(-8192),0,13035],#[(-8192),0,14971,23163,31355,23163,10688,6603]],(-14),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[199645,224221,248797,308743,297949,322525,347101,371677],#[(-199645),(-175069),(-150493),(-125917),(-101341),(-76765),(-52189),(-27613)],#[(-147456),(-122880),(-98304),(-73728),(-49152),(-24576),0,24576]],(-28),180224,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-7757),(-12062),(-16582),(-10994),(-15514),(-19819),(-24339),(-28644)],#[7757,3237,(-1069),4305,0,(-4520),(-8825),(-13345)],#[0,(-4520),(-8825),(-633),(-7757),(-12277),(-16582),(-21102)]],(-14),(-21103),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[43182,44782,47278,49774,51164,51164,55260,56649],#[0,(-53870),(-51374),(-48385),(-44728),(-45889),(-44499),(-40403)],#[3539,(-9371),(-6875),11292,11292,(-1390),0,38801]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-174),0,0,2935,2935,3109,14730,282113],#[(-74288),(-74114),(-71407),(-71179),(-71179),(-71004),(-70776),0],#[(-174),0,2706,2935,4939,3109,3338,21633]],(-21),(-63974),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-36820),(-12288),0,12288,12288,0,(-24576),(-46073)],#[(-12244),44,24576,36864,36864,24576,0,(-36864)]],(-7),1580,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-124538),(-87674),(-63098),(-3841),0,(-34301),(-46589),(-71165)],#[(-682788),(-645924),(-621348),(-483236),(-609060),(-621348),(-645924),(-629415)]],(-21),(-678689),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-9143),(-6647),(-5486),(-3904),(-1161),0,0,2743],#[25655,(-3904),(-2743),0,2743,2743,5239,61423],#[(-10971),(-8228),(-5486),(-4325),(-4325),(-1582),0,24291]],(-21),(-3621),2^60⟩,⟨EasternCensus.owner72,true,#[#[1033037,1033704,1035039,1035039,1035707,1037042,1037042,1267562],#[802692,803359,804027,804694,806193,805362,806697,854058],#[711318,712653,713321,713321,715324,715324,715323,733125]],(-21),2558329,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-6783),45414,0,150320,(-24576),(-24576),0,30169],#[(-103897),(-54745),(-24576),0,62193,24576,24576,0]],(-19),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[101034,205443,223914,248490,248490,237512,212936,262088],#[(-92135),(-113904),(-73728),(-24576),0,0,(-24576),(-35554)]],(-21),216008,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-8080),2160,(-8077),(-4949),(-10240),0,9336,19576],#[(-10240),0,9336,19576,14285,17413,7176,17416]],(-14),9336,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-2779),7461,(-2718),(-1887),8353,8868,20596],#[205013,215253,215768,226008,226839,216660,226900,224121]],(-14),224121,2^60⟩),(⟨EasternCensus.owner76,false,#[#[19036,(-3492),(-22528),(-20654),(-20480),(-22528),0,(-22528)],#[91603,19036,41564,39516,40019,41564,22528,0]],(-14),19036,2^60⟩,⟨EasternCensus.owner76,true,#[#[1094742,1119255,1094742,1096790,1096790,1094916,1122592,1094916],#[54180,(-22702),(-174),(-2048),(-2048),668,(-22528),0]],(-14),1094742,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[18655,18818,0,21530,20681,2493,22973,47439],#[(-168641),(-148161),(-127681),(-86450),(-145668),(-125188),(-144006),0]],(-14),(-125188),2^60⟩,⟨EasternCensus.owner77,true,#[#[793459,724499,704019,790336,744998,765478,784296,804776],#[(-136248),(-115768),(-96950),(-76470),(-41264),(-35490),(-55970),0]],(-14),668528,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-14928),(-2640),(-12067),(-13896),(-1608),10680,22968],#[178711,190999,203287,215575,213746,204319,216607,204319]],(-14),201679,2^60⟩,⟨EasternCensus.owner78,true,#[#[619912,607624,618971,606683,607514,619802,626075,637046],#[(-18075),(-7104),(-831),11457,12288,0,11348,(-940)]],(-14),618971,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[395255,375406,356974,349786,349786,375856,394288,431023],#[(-44502),(-26070),0,139556,18432,11243,(-7189),(-25621)]],(-14),368217,2^60⟩,⟨EasternCensus.owner79,true,#[#[50744,26254,7822,0,(-33541),21755,40187,21755],#[18432,0,55296,73728,199298,32365,13933,(-4499)]],(-14),40187,2^60⟩),(⟨EasternCensus.owner81,false,#[#[1039611,1068283,1039611,1022066,1022569,1045097,1073558,1074719],#[(-35108),(-33947),(-5486),17042,17545,0,(-28672),660]],(-14),1039611,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-24962),(-3338),(-29303),(-49381),(-51164),(-28672),0,(-3155)],#[3155,0,28672,51164,49381,29303,3338,24962]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[227328,56457,25737,0,503,40302,59444,85181],#[(-85181),(-59444),(-31223),(-503),0,(-25737),(-56457),(-49413)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[231469,56283,30558,0,505,31225,59621,253276],#[(-81042),(-59621),(-31225),(-505),0,(-30558),(-56283),(-59235)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[65536,49152,32768,16384,35831,16384,0,(-16384)],#[32768,16384,0,(-16384),0,(-16384),(-32768),(-49152)]],(-14),16384,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-147456),(-131072),(-114688),(-65536),(-16384),0,16384,32768],#[(-131072),(-114688),(-98304),(-49152),0,16384,32768,49152]],(-14),(-98304),2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,258883,158724,475053,785408,2048000,401121,1219671,167940,3118080,158724,1219671,846315,1219671,209749,1222961,1219671,3325952,1219672,581280,1219672,4887552,1219671,1219670,1219670,1256763,1219671,6974464,283850,1219671,466868,241343,578575,6773760,32768,1219671,449460,4849664,32768,5152768,32768,1219674,1219673,350877,32768,7275520,188124,1219672,446995,1219672,32768,1219670,532108,4963328,1219669,430977,32768,8881152,32768,380435,1521805,1219671],#[0,0,1926817,1530681,1532684,1945459,2863260,0,0,1536665,886756,597952,598458,887388,1551648,2902971,1931366,886546,353628,131072,131072,358122,889884,1958126,1535325,597777,131072,0,0,131072,601115,0,1535325,598280,131072,0,0,131244,601618,1557133,1938227,892031,359112,131072,131072,361116,895369,0,0,1555547,896127,0,601444,896530,1573725,0,0,2868100,1950892,1566448,1567946,0,2965966,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[],#[9],#[5,10],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[5,7],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6806768622157954684
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,506⟩),(5,⟨1,1,998⟩,⟨1,1,1498⟩),(7,⟨1,1,(-170)⟩,⟨1,1,1498⟩),(9,⟨1,1,0⟩,⟨1,1,210⟩),(11,⟨1,1,1828⟩,⟨1,1,668⟩),(13,⟨1,1,1828⟩,⟨1,1,668⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m26,m26,m26,m26,m26,m26,m27,m1,m26,m26,m26,m2,m26,m26,m26,m26,m26,m26,m26,m3,m26,m26,m26,m4,m26,m26,m26,m26,m26,m5,m26,m26,m26,m26,m28,m7,m26,m26,m26,m8,m26,m9,m26,m26,m26,m26,m26,m10,m26,m26,m26,m26,m26,m26,m26,m11,m26,m26,m26,m12,m26,m26,m26,m26]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 506 #[0,(-1771),(-3542),(-5313),(-7084),(-8855),(-10626),(-12397)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 998 #[0,(-3493),(-6986),(-10479),(-13972),(-17465),(-20958),(-24451),(-27944)]) (.straight 1 1498 #[0,(-5243),(-10486),(-15729),(-20972),(-26215),(-31458),(-36701),(-41944)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-20808),(-19822),(-17774),(-15945),(-14117),(-12288),(-6144),0,6144,26742,28570,30399,32228,38372,58970]) (.tiny #[0,2048,0,2048,4051,403,2451,4454,6502,4454,4857,6905,4857,6905,8909]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 (-170) #[0,595,1190,1785,2380,2975,3570]) (.straight 1 1498 #[0,(-5243),(-10486),(-15729),(-20972),(-26215),(-31458)]) rfl rfl rfl EasternCensus.covers36,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[123984,(-11088),(-6992),(-11088),(-6992),(-9640),(-5544),(-9640),(-5544),(-9640),(-4096),0,(-4096),0,(-4096)]) (.straight 1 (-12288) #[0,1248,38112,147834]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 210 #[0,(-735),(-1470),(-2205),(-2940),(-3675),(-4410)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1828 #[0,(-6398),(-12796),(-19194),(-25592),(-31990)]) (.straight 1 668 #[0,(-2338),(-4676),(-7014),(-9352),(-11690)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1828 #[0,(-6398),(-12796),(-19194),(-25592)]) (.straight 1 668 #[0,(-2338),(-4676),(-7014),(-9352)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.straight 1 24576 #[0,199645,0,(-147456)]) (.tiny #[0,(-4520),(-8826),(-13345),(-17651),(-12277),(-16583),(-21102),(-25408),(-29927),(-24339),(-28859),(-33164),(-37684),(-41989)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[43182,(-10688),(-9088),(-6592),(-4096),(-2707),(-2706),(-210),2779,5275,5275,6665,10760,12150,16246]) (.tiny #[(-74462),(-74288),(-74288),(-74114),(-71407),(-71179),(-71179),(-71004),(-70776),(-68070),(-67895),(-67667),(-56046),14730,282113]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[16512,(-13047),(-11886),(-9390),(-8229),(-6647),(-3904),(-3904),(-2743),0,2743,2743,5239,7982,64166]) (.tiny #[1835729,1836396,1837063,1837731,1838398,1838399,1839066,1840401,1840401,1841069,1842404,1842404,1843739,1891100,2121620]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChartdd509bfcc0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1d77963c6d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{6,7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,52,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-1897),(-1355),(-813),(-271),271,813,1355,1897]),(-44),(-1355),2^60⟩),(⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-6468),(-4620),(-2772),(-924),924,2772,4620,6468]),(-44),(-11088),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-7413),(-5295),(-3177),(-1059),1059,3177,5295,7413]),(-46),(-10590),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[19938,26082,28130,30178,31684,33732,39876,58679],#[(-19938),(-13794),(-11746),(-5602),(-3554),(-1506),0,2048],#[(-14336),(-8192),(-6144),0,106963,7650,5602,7650]],(-18),15842,2^60⟩,⟨EasternCensus.owner34,true,#[#[6024,8072,6024,12710,13252,7409,11083,29164],#[(-6024),663,(-1385),663,(-964),0,2048,0],#[53107,(-1385),4096,6144,8192,6144,0,7831]],(-28),8072,2^60⟩),(⟨EasternCensus.owner36,false,(Array.replicate 6 #[210,150,90,30,(-30),(-90),(-150),(-210)]),(-49),1296,2^60⟩,⟨EasternCensus.owner36,true,(Array.replicate 6 #[(-1897),(-1355),(-813),(-271),271,813,1355,1897]),(-53),4246,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner41,false,#[#[794338,670705,674801,678897,682993,687089,691185,695281],#[(-4096),0,4096,8192,12288,16384,20480,24576],#[(-28672),(-24576),(-20480),38034,27372,(-8192),(-4096),0]],(-26),687089,2^60⟩,⟨EasternCensus.owner41,true,#[#[0,(-12288),(-24576),(-36864),(-21574),(-80841),(-93129),(-105417)],#[0,(-12288),(-24576),(-13352),(-49152),(-80841),(-93129),(-105417)],#[265924,253636,241348,257762,216772,185083,172795,160507]],(-12),164603,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-1617),(-1155),(-693),(-231),231,693,1155,1617]),(-49),2922,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[112248,102400,98304,86016,95794,140981,0,138059],#[4096,0,(-9848),(-22136),(-42616),(-71288),(-108152),(-153208)]],(-2),106496,2^60⟩,⟨EasternCensus.owner61,true,#[#[878366,874270,905582,857886,845598,906707,796446,759582],#[53248,40960,36864,85042,82763,0,(-28672),(-65536)]],(-4),915230,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6538),(-4670),(-2802),(-934),934,2802,4670,6538]),(-35),1626,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-2107),(-1505),(-903),(-301),301,903,1505,2107]),(-35),2259,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6538),(-4670),(-2802),(-934),934,2802,4670,6538]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-2107),(-1505),(-903),(-301),301,903,1505,2107]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[941709,783119,838415,1028749,912143,930575,936719,942863],#[679078,0,55296,837953,280486,147456,153600,159744]],(-26),1096463,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-136011),(-184320),(-129024),(-86016),(-55296),(-24576),(-6144),0],#[(-215040),(-147456),172223,(-49152),(-18432),0,6144,36864]],(-26),6144,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[(-11093),(-19285),(-29962),(-21770),(-24385),(-16193),0,14175],#[123889,140082,148274,217816,153851,162043,153851,143174]],(-14),132081,2^60⟩,⟨EasternCensus.owner67,true,#[#[767378,765555,757363,749171,749794,760074,768266,776458],#[(-8192),0,10280,18472,19095,10903,2711,4919]],(-14),768266,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-107957),(-83381),(-63779),(-39203),(-19602),0,24576,44178],#[107957,132533,152134,176710,196312,215913,240489,260091],#[(-44178),(-19602),0,24576,44178,63779,88355,107957]],(-28),248681,2^60⟩,⟨EasternCensus.owner68,true,#[#[0,(-8162),(-16324),(-1004),(-16294),(-24456),(-32617),124762],#[0,(-8162),(-16324),(-8132),(-16294),(-24456),(-32617),(-40779)],#[16324,8162,0,8192,30,(-8132),(-16294),(-24456)]],(-14),(-24456),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-8072),(-7409),(-4939),0,0,0,3132,5602],#[(-8072),(-8072),(-5602),(-2470),0,0,2470,84460],#[2831,(-10541),(-8072),9818,9818,(-2470),0,2470]],(-21),(-6446),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-3012),(-1626),(-1626),0,0,0,1385,1385],#[53248,0,1626,1626,3012,3012,3012,76388],#[1137052,1137052,1138678,1138678,1140063,1140063,1140063,1141690]],(-21),1144159,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-23918),0,12288,24576,24576,12288,(-12288),(-7705)],#[(-48494),(-36206),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),(-22382),2^60⟩,⟨EasternCensus.owner71,true,#[#[284050,287689,312265,366035,368284,342638,330350,305774],#[(-166189),(-129325),(-104749),(-92461),61048,(-104749),(-129325),(-111240)]],(-21),214849,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[0,2470,2470,4939,8072,10541,10541,13011],#[0,0,2470,19396,19396,8072,10541,67413],#[1065010,1069156,1070612,1073082,1073082,1076214,1078684,1103752]],(-21),1088231,2^60⟩,⟨EasternCensus.owner72,true,#[#[1388233,1388233,1388233,1388233,1391245,1391245,1391245,1391245],#[14336,(-3012),(-3012),0,0,0,0,3012],#[(-3012),0,0,0,542,3012,9156,20129]],(-21),1392841,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-49152),0,24576,24576,24576,24576,0,24576],#[(-68442),(-24576),0,24576,83958,0,0,0]],(-19),27648,2^60⟩,⟨EasternCensus.owner74,true,#[#[580839,609561,594281,618857,618857,618857,594281,605967],#[(-16585),(-43530),(-4317),106064,105603,69240,7369,7369]],(-21),629298,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,(-10240),1265,11505,9638,19878,19943,25670],#[(-17779),(-12052),(-11987),0,(-3614),7891,18131,7891]],(-14),7891,2^60⟩,⟨EasternCensus.owner75,true,#[#[984807,995047,1005287,995047,994987,1004338,994098,1003731],#[0,9633,(-607),8744,8684,(-1556),8684,18924]],(-14),1003731,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-4759),17769,(-1205),0,0,(-1205),21323,(-1205)],#[49694,(-22528),0,(-1205),1385,0,(-18974),88435]],(-14),(-1205),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-1273906),(-1249812),(-1273906),(-1271858),(-1271316),(-1272521),(-1249993),(-952782)],#[1324685,1249993,1272521,1271316,1271858,1273906,1251378,1347825]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[1172656,1167606,1073413,1089119,1168289,1148431,1168911,1197924],#[390721,411201,431681,472360,490993,506699,486219,567311]],(-14),1580112,2^60⟩,⟨EasternCensus.owner77,true,#[#[10672,0,(-20480),0,1245,(-19235),(-1496),18984],#[(-39464),(-18984),(-1245),(-21725),(-20480),0,(-20480),(-31152)]],(-14),(-20480),2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,12288,0,7961,6094,18382,20219,25670],#[564390,569841,571678,583966,582099,590060,577772,590060]],(-14),590060,2^60⟩,⟨EasternCensus.owner78,true,#[#[4804,2696,0,11500,11440,34470,11440,23728],#[(-23728),(-11440),(-23728),(-11440),(-11500),0,(-2696),(-4804)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[154619,132979,114547,106963,88531,143827,162259,193360],#[(-180691),(-162259),(-106963),0,(-106963),(-114547),(-132979),(-151411)]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[35589,8197,(-10235),(-18512),(-18432),0,18432,36864],#[(-18432),0,18432,36864,36944,28667,10235,(-8197)]],(-14),18432,2^60⟩),(⟨EasternCensus.owner81,false,#[#[2569728,2596422,2581002,2552330,2554920,2578291,2606963,2830266],#[(-53007),(-52043),(-23371),0,2590,(-26082),(-41502),(-14808)]],(-14),2554920,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-1193020),(-1170422),(-1198973),(-1221501),(-1213972),(-1197588),(-1168916),(-949710)],#[1169880,1168916,1197588,1213972,1221501,1198973,1170422,1193020]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[225521,54453,27708,0,2590,34274,64994,90534],#[0,25540,57224,87944,90534,62825,36081,38199]],(-14),90533,2^60⟩,⟨EasternCensus.owner82,true,#[#[1357262,1355284,1324564,1293844,1301373,1326070,1356790,1380402],#[1030736,1054349,1085069,1109765,1117294,1086574,1055854,1053877]],(-14),2411138,2^60⟩),(⟨EasternCensus.owner83,false,(Array.replicate 2 #[32768,16384,0,(-16384),(-32768),(-49152),(-65536),(-81920)]),(-14),(-49152),2^60⟩,⟨EasternCensus.owner83,true,#[#[28808,45192,61576,110728,154689,171073,187457,203841],#[(-76730),(-60346),(-43962),0,49152,65536,81920,98304]],(-14),127111,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,260668,160995,526517,785408,2048000,403426,1584480,167967,3118080,158751,1584479,1584480,1584479,155651,1584480,1584480,3325952,1584481,1584480,(-1127113),4887552,1584481,626533,962545,1584479,1584479,6974464,1584479,1584480,468600,362857,581004,6773760,32768,420141,451192,4849664,32768,5152768,32768,996897,1584481,1584479,32768,7275520,189141,1584481,1584479,1584482,32768,1584481,532346,4963328,1584480,1584479,32768,8881152,32768,1584480,1584480,1584479],#[0,0,1924694,1528531,1529615,1951859,2865839,0,0,1532676,884074,596149,596691,885459,1545976,2910649,1929335,884917,353880,131072,131072,355506,887929,1960317,1533592,596149,131072,0,0,131072,597655,0,1533592,598739,131072,0,0,131072,600245,1556731,1948457,890521,359244,131072,131072,361050,893531,0,0,1561957,894615,599703,0,896001,1574501,0,0,2877943,1956916,1567274,1567816,0,2933861,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[],#[9],#[5,10],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[5,7],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6804516822344269436
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,542⟩),(5,⟨1,1,1848⟩,⟨1,1,2118⟩),(7,⟨1,1,(-60)⟩,⟨1,1,542⟩),(9,⟨1,1,0⟩,⟨1,1,462⟩),(11,⟨1,1,1868⟩,⟨1,1,602⟩),(13,⟨1,1,1868⟩,⟨1,1,602⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m29,m29,m29,m29,m29,m29,m30,m1,m29,m29,m29,m2,m29,m29,m29,m29,m29,m29,m29,m3,m29,m29,m29,m4,m29,m29,m29,m29,m29,m5,m29,m29,m29,m29,m31,m7,m29,m29,m29,m8,m29,m9,m29,m29,m29,m29,m29,m10,m29,m29,m29,m29,m29,m29,m29,m11,m29,m29,m29,m12,m29,m29,m29,m29]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 542 #[0,(-1897),(-3794),(-5691),(-7588),(-9485),(-11382),(-13279)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1848 #[0,(-6468),(-12936),(-19404),(-25872),(-32340),(-38808),(-45276),(-51744)]) (.straight 1 2118 #[0,(-7413),(-14826),(-22239),(-29652),(-37065),(-44478),(-51891),(-59304)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,6144,8192,10240,11746,13794,19938,21986,28130,30178,31684,33732,35780,41924,60727]) (.tiny #[0,2048,0,6686,4639,1385,5059,6024,8072,6024,7409,9457,7409,11083,29164]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 (-60) #[0,210,420,630,840,1050,1260]) (.straight 1 542 #[0,(-1897),(-3794),(-5691),(-7588),(-9485),(-11382)]) rfl rfl rfl EasternCensus.covers36,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 4096 #[0,666609,662513,633841]) (.tiny #[0,(-12288),(-24576),(-36864),(-49152),(-80841),(-93129),(-105417),(-117705),(-129993),(-161682),(-173970),(-186258),(-198546),(-210834)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 462 #[0,(-1617),(-3234),(-4851),(-6468),(-8085),(-9702)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1868 #[0,(-6538),(-13076),(-19614),(-26152),(-32690)]) (.straight 1 602 #[0,(-2107),(-4214),(-6321),(-8428),(-10535)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1868 #[0,(-6538),(-13076),(-19614),(-26152)]) (.straight 1 602 #[0,(-2107),(-4214),(-6321),(-8428)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[0,24576,44177,68753,88355,107956,132532,152134,176710,196311,215913,240489,260091,284667,304269]) (.tiny #[0,(-8162),(-16324),(-24486),(-32648),(-24456),(-32618),(-40780),(-48941),(-57103),(-48912),(-57073),(-65235),(-73396),83983]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-16144),(-16144),(-15481),(-13011),(-10541),(-8072),(-8072),(-5602),(-2470),0,0,2470,5602,8072,90062]) (.tiny #[50236,(-3012),(-1626),(-1626),0,0,0,1385,1385,3011,3011,3012,4397,4397,77773]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[0,0,2470,2470,4939,7409,10541,10541,13011,15480,18613,18613,21082,23552,80424]) (.tiny #[1402569,1385221,1385221,1385221,1385221,1385221,1388233,1388233,1388233,1388233,1391245,1391245,1391245,1391245,1394257]) rfl rfl rfl EasternCensus.covers72,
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
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.straight 1 (-16384) #[0,32768,65536]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart1d77963c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbf5d43714c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,31,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-44),5120,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-3633),(-2595),(-1557),(-519),519,1557,2595,3633]),(-44),(-2595),2^60⟩),(⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-3717),(-2655),(-1593),(-531),531,1593,2655,3717]),(-44),(-6372),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-5474),(-3910),(-2346),(-782),782,2346,3910,5474]),(-46),(-7820),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-16557),(-13096),(-11048),(-10048),(-11711),(-5855),0,17208],#[16557,22412,28268,34123,39979,45834,44171,50027],#[(-26854),(-20999),(-15144),(-9288),111130,(-1385),0,(-2048)]],(-18),3461,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-1543),0,(-2048),(-505),(-757),(-1010),1038,3086],#[252,0,(-252),1291,1038,786,2329,281],#[(-4629),(-2581),(-533),(-786),(-1038),505,(-1543),0]],(-28),(-1262),2^60⟩),(⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-3353),(-2395),(-1437),(-479),479,1437,2395,3353]),(-61),6805,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-3395),(-2425),(-1455),(-485),485,1455,2425,3395]),(-61),6871,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner41,false,#[#[(-12288),(-8192),(-4096),0,4096,8192,12288,16384],#[(-1025519),(-1021423),(-1017327),(-1013231),(-1009135),(-1005039),(-1000943),(-996847)],#[0,4096,8192,102981,24576,20480,24576,28672]],(-26),(-984559),2^60⟩,⟨EasternCensus.owner41,true,#[#[(-486564),(-498852),(-511140),(-503765),(-535716),(-548004),(-560292),(-572580)],#[0,(-12288),(-24576),4732,(-49152),(-61440),(-73728),(-86016)],#[(-927351),(-939639),(-951927),(-964215),(-976503),(-988791),(-1001079),(-1013367)]],(-12),(-1495835),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-1211),(-865),(-519),(-173),173,519,865,1211]),(-49),2574,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-33603),(-43956),(-48052),(-55298),(-58022),0,(-146356),(-8304)],#[47216,43120,32768,20480,0,(-28672),(-65536),(-110592)]],(-2),3260,2^60⟩,⟨EasternCensus.owner61,true,#[#[24576,12288,0,(-4096),(-3651),(-36864),(-65536),(-102400)],#[16384,12288,0,(-12288),(-24576),(-45056),(-73728),(-110592)]],(-4),16384,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6055),(-4325),(-2595),(-865),865,2595,4325,6055]),(-35),1695,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-2723),(-1945),(-1167),(-389),389,1167,1945,2723]),(-35),2171,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6055),(-4325),(-2595),(-865),865,2595,4325,6055]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-2723),(-1945),(-1167),(-389),389,1167,1945,2723]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-215040),(-17034),(-92160),107443,(-18432),0,6144,24576],#[(-857011),(-789427),(-734131),0,(-660403),(-641971),(-623539),(-617395)]],(-26),(-611251),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-276480),(-196608),25201,(-8885),(-8885),0,18432,24576],#[(-27201),(-153600),(-98304),(-55296),25959,(-6144),0,123890]],(-26),24576,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[0,(-8192),0,(-8192),(-12539),(-4347),10173,25299],#[(-14520),0,8192,81665,71673,3845,12037,3845]],(-14),3845,2^60⟩,⟨EasternCensus.owner67,true,#[#[4286,3332,(-2692),(-10884),(-10438),0,8192,16384],#[(-18630),(-10438),0,69540,8637,445,(-5578),(-3310)]],(-14),(-2247),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-97914),(-73338),(-57084),(-32508),(-16254),0,24576,40830],#[97914,122490,138744,163320,179574,195828,220404,236658],#[(-118721),(-94145),(-77891),(-53315),0,(-20807),3769,20023]],(-28),150705,2^60⟩,⟨EasternCensus.owner68,true,#[#[4664,0,(-4664),(-9329),(-13993),(-18658),(-23322),(-27987)],#[27987,23322,18658,13993,9329,4664,0,(-4664)],#[27987,23322,18658,26850,18658,4664,0,(-4664)]],(-14),27986,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[10110,10110,14350,16860,17812,17812,20494,23004],#[42330,(-8653),(-6144),0,(-952),(-952),0,76027],#[(-11970),(-20956),(-18446),(-14206),(-13254),(-13254),(-12302),21794]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-2279),(-1240),(-1240),1615,1615,1615,2653,2653],#[(-6749),(-6749),(-3894),(-3894),(-2856),(-2856),(-2856),0],#[6130,(-2856),0,1038,1038,1038,1038,27547]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-921462),(-896886),(-883399),(-871111),(-871111),(-883399),(-907975),(-927195)],#[(-13487),0,24576,36864,36864,24576,0,(-36864)]],(-7),(-883062),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-36864),0,24576,36864,75571,40473,28185,3609],#[0,36864,61440,73728,73728,61440,36864,40473]],(-21),78873,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-11598),(-9392),(-9392),(-6406),(-4200),(-2945),(-2945),47817],#[26689,0,1255,19687,18024,6447,8653,59415],#[(-8110),(-2824),(-2918),0,(-1663),543,13560,24616]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[4750,6005,7325,7325,8644,9899,9899,11218],#[0,(-13793),(-13793),(-12473),(-10464),(-11154),(-9899),21418],#[(-5213),(-3894),(-2574),(-2574),(-566),0,8774,16204]],(-21),(-1861),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-8187),0,(-3027),2393,2393,2393,18872,18872],#[(-49152),0,24576,24576,123110,41055,41055,46474]],(-19),46519,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-4455),0,(-21338),3238,3238,3238,3238,10170],#[(-12202),(-63009),(-31508),87567,0,0,0,0]],(-21),6310,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-159154),(-165710),(-155470),(-145230),(-150672),(-140432),(-147744),(-137504)],#[(-7726),2514,(-4798),5442,0,10240,20480,24280]],(-14),(-145230),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-10240),0,10240,1069,1260,11500,18014,7774],#[10456,0,6514,16754,16945,7774,18014,28254]],(-14),18014,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-2856),25340,(-2856),2048,2048,0,22528,45056],#[(-45056),(-22528),0,(-2048),(-2048),5192,(-19672),80931]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,24302,0,1010,2048,0,28196,315897],#[(-50724),(-22528),0,(-2048),(-1010),1384,(-22528),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[(-140636),(-79196),(-17756),2724,0,(-13719),17002,42816],#[(-157638),(-126917),(-106437),(-61635),(-122880),(-61440),0,20480]],(-14),(-120156),2^60⟩,⟨EasternCensus.owner77,true,#[#[10005,(-67127),(-87607),(-83214),(-11320),(-29267),0,20480],#[(-665888),(-636621),(-616141),(-574927),(-562194),(-557801),(-578281),(-521169)]],(-14),(-645408),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-12288),0,32591,0,(-3394),8894,6548,9362],#[(-2814),0,(-2346),9942,6548,(-5740),6548,27144]],(-14),6548,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-181070),(-179892),(-167604),(-171397),(-171206),(-158918),(-171206),(-165104)],#[6186,12288,0,12288,12480,8687,20975,22152]],(-14),(-158918),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[(-370840),(-397595),(-452891),(-414176),(-452891),(-397595),(-373933),(-337075)],#[(-1545280),(-1521618),(-1466322),(-1447890),(-1466322),(-1447890),(-1466322),(-1521618)]],(-14),(-1900781),2^60⟩,⟨EasternCensus.owner79,true,#[#[25926,7494,(-10938),(-23919),(-23295),0,18432,36864],#[0,18432,41727,221921,60783,47802,29370,10938]],(-14),36864,2^60⟩),(⟨EasternCensus.owner81,false,#[#[255605,282480,253808,231626,231626,256664,285336,508819],#[(-35148),(-31181),0,22528,22528,346,(-28326),(-1451)]],(-14),254154,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-17365),0,(-28672),(-50854),(-49816),(-24778),3894,217867],#[(-4052),(-3894),27634,49816,50854,28672,0,17365]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[136668,(-31398),(-62118),(-87646),(-87646),(-56926),(-28542),0],#[0,28542,56926,87646,87646,62118,31398,678]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[62420,55210,29336,(-1038),0,30374,59103,83838],#[(-83838),(-59103),(-30374),0,1038,(-29336),(-55210),(-62420)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[16384,0,(-16384),57925,(-16384),(-32768),(-49152),(-65536)],#[0,(-16384),(-32768),(-49152),(-65536),(-49152),(-65536),(-81920)]],(-14),(-65536),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-134851),(-118467),(-102083),(-58481),0,7055,23439,39823],#[0,16384,32768,81920,125522,141906,158290,174674]],(-14),39823,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,258828,158809,477676,185722,2048000,400818,580544,167848,3118080,158632,687864,837760,432607,175075,432609,189472,3325952,972353,432608,147457,4887552,419198,432610,432606,800852,432605,6974464,195167,432607,466773,353974,581789,6773760,32768,406555,449365,4849664,32768,5152768,32768,1015970,1441092,309523,32768,7275520,186721,432609,432606,1042020,32768,432609,535329,4963328,509654,432606,32768,8881152,32768,469138,1621711,432607],#[0,0,1923155,1527663,1529670,1941128,2859102,0,0,1531628,886855,597741,598779,887893,1544296,2889172,1925541,886511,354131,131072,131072,358040,890402,1954226,1533134,597741,131072,0,0,131072,601635,0,1531470,597741,131072,0,0,131072,601635,1552890,1937797,891701,358892,131072,131072,361226,895594,0,0,1555290,895508,600597,601635,896546,1568732,0,0,2870489,1950894,1561427,1562400,0,2940078,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[],#[9],#[5,10],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[5,7],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18439988399390326783,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584295,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6809020421971639932
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,1038⟩),(5,⟨1,1,1062⟩,⟨1,1,1564⟩),(7,⟨1,1,958⟩,⟨1,1,970⟩),(9,⟨1,1,0⟩,⟨1,1,346⟩),(11,⟨1,1,1730⟩,⟨1,1,778⟩),(13,⟨1,1,1730⟩,⟨1,1,778⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠3 ∧ s≠4 ∧ s≠32) → (i=6 → s≠18 ∧ s≠38 ∧ s≠51 ∧ s≠52) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠32 → chart.extra 34 s=true:=by decide +kernel
 have blocked6:∀s:Cell,s≠18 ∧ s≠38 ∧ s≠51 ∧ s≠52 → chart.extra 6 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → i≠6 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34 h6
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq6:i=6
 · subst i; exact blocked6 s (h6 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34 eq6) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m32,m32,m32,m32,m32,m32,m33,m1,m32,m32,m32,m2,m32,m32,m32,m32,m32,m32,m32,m3,m32,m32,m32,m4,m32,m32,m32,m32,m32,m5,m32,m32,m32,m32,m34,m7,m32,m32,m32,m8,m32,m9,m32,m32,m32,m32,m32,m10,m32,m32,m32,m32,m32,m32,m32,m11,m32,m32,m32,m12,m32,m32,m32,m32]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176]) (.straight 1 1038 #[0,(-3633),(-7266),(-10899),(-14532),(-18165),(-21798),(-25431)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1062 #[0,(-3717),(-7434),(-11151),(-14868),(-18585),(-22302),(-26019),(-29736)]) (.straight 1 1564 #[0,(-5474),(-10948),(-16422),(-21896),(-27370),(-32844),(-38318),(-43792)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,3461,5509,6509,4846,10701,16557,22412,28268,34123,32460,38316,44171,50027,67235]) (.tiny #[(-1291),(-1543),(-1796),(-2048),(-2300),(-758),(-1010),(-1262),281,(-1767),(-224),(-476),(-729),1319,3367]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 958 #[0,(-3353),(-6706),(-10059),(-13412),(-16765),(-20118),(-23471)]) (.straight 1 970 #[0,(-3395),(-6790),(-10185),(-13580),(-16975),(-20370),(-23765)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 4096 #[0,(-12288),(-1037807),(-1037807)]) (.straight 1 (-12288) #[0,(-486564),(-486564),(-1413915)]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 346 #[0,(-1211),(-2422),(-3633),(-4844),(-6055),(-7266)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1730 #[0,(-6055),(-12110),(-18165),(-24220),(-30275)]) (.straight 1 778 #[0,(-2723),(-5446),(-8169),(-10892),(-13615)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1730 #[0,(-6055),(-12110),(-18165),(-24220)]) (.straight 1 778 #[0,(-2723),(-5446),(-8169),(-10892)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[0,24576,40830,65406,81660,97914,122490,138744,163320,179574,195828,220404,236658,261234,277488]) (.tiny #[32651,27986,23322,18657,13993,9328,4664,0,(-4665),(-9329),(-13994),(-18658),(-23323),(-27987),(-32651)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[52440,1457,1457,3966,8206,9158,9158,10110,14350,16860,16860,17812,20494,23004,99031]) (.tiny #[(-9028),(-9028),(-7989),(-7989),(-5135),(-5135),(-5135),(-4096),(-4096),(-1241),(-1241),(-1241),(-203),(-203),2653]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[15091,(-11598),(-10343),(-9392),(-8137),(-5151),(-2945),(-2945),(-1690),2247,3502,3502,5708,56470,107232]) (.tiny #[4750,(-9043),(-9043),(-7788),(-6468),(-6468),(-5149),(-3894),(-3894),(-2575),(-1255),(-1255),0,1319,32636]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChartbf5d43714c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart05efeaad9a
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,39,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-434),(-310),(-186),(-62),62,186,310,434]),(-95),264,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-434),(-310),(-186),(-62),62,186,310,434]),(-105),884,2^60⟩),(⟨EasternCensus.owner10,false,(Array.replicate 7 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-42),17408,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[3367,2405,1443,481,(-481),(-1443),(-2405),(-3367)]),(-44),2405,2^60⟩)),((⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-5880),(-4200),(-2520),(-840),840,2520,4200,5880]),(-44),(-10080),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-4417),(-3155),(-1893),(-631),631,1893,3155,4417]),(-46),(-6310),2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-19379),(-13235),(-11187),(-9506),(-7825),(-6144),0,6144],#[(-265656),(-259512),(-257464),(-251320),(-245176),(-243495),(-241814),(-240133)],#[(-6144),0,2048,129282,189415,11921,13602,15283]],(-18),(-261560),2^60⟩,⟨EasternCensus.owner34,true,#[#[6085,8133,6085,9128,17639,10123,12171,14219],#[(-6085),(-4037),(-6085),(-3043),0,(-2048),0,(-2048)],#[(-939255),(-937207),(-935159),(-936212),(-933169),(-931121),(-933169),(-914238)]],(-28),(-927084),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-4837),(-3455),(-2073),(-691),691,2073,3455,4837]),(-61),9137,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-3367),(-2405),(-1443),(-481),481,1443,2405,3367]),(-61),6827,2^60⟩),(⟨EasternCensus.owner41,false,#[#[24576,20480,16384,12288,8192,4096,0,(-4096)],#[12288,8192,4096,0,(-4096),(-8192),(-12288),(-16384)],#[4096,0,(-4096),0,(-4096),(-16384),(-20480),(-24576)]],(-24),(-8192),2^60⟩,⟨EasternCensus.owner41,true,#[#[(-12288),(-16384),(-20480),(-24576),(-28672),(-32768),(-36864),(-40960)],#[12288,8192,4096,0,(-4096),(-8192),(-12288),(-16384)],#[20480,16384,12288,8192,25678,0,(-4096),(-8192)]],(-12),(-4096),2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-3556),(-2540),(-1524),(-508),508,1524,2540,3556]),(-49),4584,2^60⟩),(⟨EasternCensus.owner61,false,#[#[12288,0,(-4096),(-16384),(-913),(-65536),(-102400),(-147456)],#[37566,33470,21182,8894,0,(-40258),(-77122),(-122178)]],(-2),37566,2^60⟩,⟨EasternCensus.owner61,true,#[#[4096,0,42801,(-9645),(-21933),42437,(-71085),(-107949)],#[(-3395),(-8944),(-13040),(-17136),(-29424),(-49904),(-78576),(-115440)]],(-4),(-8944),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5880),(-4200),(-2520),(-840),840,2520,4200,5880]),(-35),1720,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-4417),(-3155),(-1893),(-631),631,1893,3155,4417]),(-35),1929,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5880),(-4200),(-2520),(-840),840,2520,4200,5880]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-4417),(-3155),(-1893),(-631),631,1893,3155,4417]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-67584),0,146210,98304,129024,147456,153600,173969],#[492614,(-167825),208446,170780,584532,(-18432),0,6144]],(-26),159744,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-39665),(-46188),(-22961),(-98304),(-55296),3091,(-6144),0],#[(-264192),188475,110129,(-98304),46950,(-49152),(-43008),0]],(-26),(-43008),2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-1780),(-11650),(-3458),(-11650),0,8192,16384,26254],#[(-36226),(-28034),(-19842),42422,54454,(-8192),0,(-8192)]],(-14),(-11650),2^60⟩,⟨EasternCensus.owner67,true,#[#[137519,137920,146112,137920,137621,151794,159986,155578],#[(-450976),(-463072),(-448899),(-364726),(-366042),(-449198),(-441006),(-439652)]],(-14),(-303086),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-99645),(-74734),(-49823),(-24911),0,24911,49823,74734],#[(-249114),(-224202),(-199291),(-174380),(-149468),(-124557),(-99645),(-74734)],#[(-479510),(-454264),(-429688),(-404106),(-379530),(-354954),(-330042),(-305131)]],(-28),(-496566),2^60⟩,⟨EasternCensus.owner68,true,#[#[15036,12530,10024,7518,5012,2506,0,(-2506)],#[20047,17541,15036,12530,10024,7518,5012,2506],#[10024,7518,5012,31822,0,(-2506),(-5012),(-7518)]],(-14),27565,2^60⟩),(⟨EasternCensus.owner70,false,#[#[77997,90659,80716,83410,84497,84497,88453,89910],#[(-40664),(-95093),(-94006),(-89975),(-88593),(-88593),(-86269),0],#[0,0,1457,5413,8352,6500,9194,38838]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[868,1402,3421,5439,6307,6307,8326,10345],#[(-5439),(-5439),(-3421),(-1402),0,0,1485,3504],#[7851,(-6307),(-4906),12848,(-868),(-868),0,24349]],(-21),4095,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-79649),(-61896),(-37320),0,(-25032),(-37320),(-61896),(-98760)],#[19112,43688,61440,73728,73728,61440,36864,0]],(-7),(-4385),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-36864),0,24576,36864,65785,24576,12288,(-12288)],#[0,36864,61440,73728,73728,61440,36864,24576]],(-21),62976,2^60⟩),(⟨EasternCensus.owner72,false,#[#[43224,46173,47622,49575,52523,53840,54485,57936],#[(-40541),(-59093),(-57643),(-43005),(-39942),(-52230),(-49282),0],#[(-6218),(-4901),0,0,1450,4398,5413,32620]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4679),(-3556),(-3556),0,1123,2245,2245,5802],#[(-17362),(-37222),(-36099),(-21081),(-20119),(-31420),(-30297),0],#[463805,464928,469607,469607,469607,470729,474286,480303]],(-21),439238,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-34458),(-24576),0,0,0,(-24576),(-4330),(-4330)],#[(-79841),(-44822),(-20246),(-20246),0,0,(-24576),(-24576)]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-42138),(-73728),(-24576),0,0,0,0,(-24576)],#[(-19331),(-48699),0,111686,24576,0,0,0]],(-21),3072,2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-59632),(-49392),(-59632),(-50626),(-37635),(-20480),(-10240),0],#[(-49392),(-39152),(-21997),(-9005),1235,10240,0,14435]],(-14),(-49392),2^60⟩,⟨EasternCensus.owner75,true,#[#[176,(-10064),176,(-10064),(-10240),0,10240,20317],#[(-20141),(-10064),176,10416,10240,0,10240,0]],(-14),176,2^60⟩)),((⟨EasternCensus.owner76,false,#[#[1166815,888114,865586,872495,872618,870570,899187,870570],#[0,(-22528),0,(-2048),(-666),5413,(-17544),93178]],(-14),870570,2^60⟩,⟨EasternCensus.owner76,true,#[#[256416,(-22528),(-40368),(-38320),(-38196),(-40244),(-12886),273778],#[(-9642),17716,41176,39282,38320,44596,22528,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[(-53383),(-32903),(-53383),0,1382,21862,42342,62822],#[(-116205),(-95725),(-75245),(-30756),(-20480),0,(-20480),62310]],(-14),(-53383),2^60⟩,⟨EasternCensus.owner77,true,#[#[46762,(-80091),(-59611),(-2116),(-2415),(-19074),0,20480],#[(-120576),(-100096),(-81022),(-49217),(-38067),(-40485),(-20005),0]],(-14),(-100096),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[25825,0,12288,0,15039,30146,42434,54722],#[(-54722),(-42434),(-27327),(-12288),2159,(-12288),0,(-12288)]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[12288,0,12288,0,(-176),12112,22189,34477],#[(-22189),(-9901),176,12464,12288,0,12288,0]],(-14),12288,2^60⟩),(⟨EasternCensus.owner79,false,#[#[30141,0,(-18432),0,2939,33871,52303,94932],#[(-52303),(-33871),(-2939),15493,18432,36864,18432,0]],(-14),18432,2^60⟩,⟨EasternCensus.owner79,true,#[#[160164,131191,112759,94327,96618,151914,170346,169544],#[(-75217),(-76019),(-20723),146736,0,(-18432),(-36864),(-55296)]],(-14),94327,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[0,28672,0,(-18571),(-17189),11483,34742,31380],#[(-31380),(-34742),(-11483),17189,18571,0,(-28672),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-21140),(-4812),(-33484),(-52054),(-51931),(-23259),0,(-3778)],#[3778,0,23259,51931,52054,33755,4812,21140]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[41182,53600,25307,(-1382),0,30720,60509,269534],#[(-81723),(-60509),(-30720),0,1382,(-25307),(-53600),(-41182)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[175810,0,(-29329),(-55820),(-54858),(-25908),4812,25609],#[(-54938),(-34141),(-3421),25529,26491,0,(-29329),(-60049)]],(-14),(-29329),2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[20393,4009,(-10406),30799,96335,30799,16384,0],#[(-67414),(-83798),(-98213),(-114597),0,(-57009),(-71423),(-87807)]],(-14),(-67415),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-49152),(-32768),(-16384),0,49152,65536,81920,98304],#[0,16384,32768,81920,98304,114688,131072,147456]],(-14),98304,2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140413,270737,158676,486932,186326,2048000,400486,613296,167892,3118080,158676,777170,977668,932122,246331,977660,237997,3325952,936261,547049,977659,4887552,453452,637435,977663,1357254,179351,6974464,227976,1256738,466902,269177,581836,6773760,32768,325981,449494,4849664,32768,5152768,32768,977662,977663,351522,32768,7275520,186326,977665,450319,999982,32768,977668,529737,4963328,977660,432915,32768,8881152,32768,408209,1564795,977663],#[0,0,1930246,1533236,1533365,1937704,2864028,0,0,1529749,885686,597072,596110,889106,1550423,2902647,1925750,884754,353902,131072,131072,356793,891681,1953888,1533653,595986,131072,0,0,131072,600798,1551019,1536715,597368,131072,0,0,131195,602180,0,1944600,890167,358048,131072,131195,361833,897093,0,0,1558492,894509,602057,603019,898919,1603346,0,0,2870618,1960784,1572939,1574023,0,2946335,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 6809019874363309692
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,124⟩,⟨1,1,124⟩),(4,⟨1,1,(-6144)⟩,⟨1,1,(-962)⟩),(5,⟨1,1,1680⟩,⟨1,1,1262⟩),(7,⟨1,1,1382⟩,⟨1,1,962⟩),(9,⟨1,1,0⟩,⟨1,1,1016⟩),(11,⟨1,1,1680⟩,⟨1,1,1262⟩),(13,⟨1,1,1680⟩,⟨1,1,1262⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m35,m35,m35,m35,m35,m35,m35,m36,m35,m35,m35,m2,m35,m35,m35,m35,m35,m35,m35,m3,m35,m35,m35,m4,m35,m35,m35,m35,m35,m5,m35,m35,m35,m35,m35,m7,m35,m35,m35,m8,m35,m9,m35,m35,m35,m35,m35,m10,m35,m35,m35,m35,m35,m35,m35,m11,m35,m35,m35,m12,m35,m35,m35,m35]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 124 #[0,(-434),(-868),(-1302),(-1736),(-2170),(-2604),(-3038),(-3472),(-3906),(-4340),(-4774),(-5208),(-5642),(-6076)]) (.straight 1 124 #[0,(-434),(-868),(-1302),(-1736),(-2170),(-2604),(-3038),(-3472),(-3906),(-4340),(-4774),(-5208),(-5642),(-6076)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-6144) #[0,21504,43008,64512,86016,107520,129024,150528]) (.straight 1 (-962) #[0,3367,6734,10101,13468,16835,20202,23569]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1680 #[0,(-5880),(-11760),(-17640),(-23520),(-29400),(-35280),(-41160),(-47040)]) (.straight 1 1262 #[0,(-4417),(-8834),(-13251),(-17668),(-22085),(-26502),(-30919),(-35336)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-285035),(-278891),(-276843),(-275162),(-273481),(-271800),(-265656),(-263608),(-257464),(-251320),(-249639),(-247958),(-246277),(-240133),(-233989)]) (.tiny #[0,2048,0,2048,0,3042,6085,4037,6085,4037,7080,10123,8075,10123,12171]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 1382 #[0,(-4837),(-9674),(-14511),(-19348),(-24185),(-29022),(-33859)]) (.straight 1 962 #[0,(-3367),(-6734),(-10101),(-13468),(-16835),(-20202),(-23569)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-4096) #[0,24576,36864,40960]) (.straight 1 (-4096) #[0,(-12288),0,20480]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 1016 #[0,(-3556),(-7112),(-10668),(-14224),(-17780),(-21336)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1680 #[0,(-5880),(-11760),(-17640),(-23520),(-29400)]) (.straight 1 1262 #[0,(-4417),(-8834),(-13251),(-17668),(-22085)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1680 #[0,(-5880),(-11760),(-17640),(-23520)]) (.straight 1 1262 #[0,(-4417),(-8834),(-13251),(-17668)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-348759),(-323848),(-298937),(-274025),(-249114),(-224203),(-199291),(-174380),(-149469),(-124557),(-99646),(-74734),(-49823),(-24911),0]) (.straight 1 (-2506) #[0,15036,35083,45107]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[37333,(-17096),(-16009),(-14377),(-13290),(-10596),(-10596),(-9509),(-5553),(-4096),(-4096),(-1772),1317,3641,89910]) (.tiny #[(-4571),(-4571),(-4037),(-2019),0,868,868,2886,4905,6307,6307,7792,9811,11830,13849]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[2683,(-15869),(-14419),(-11471),(-10021),(-9006),(-6058),(-4608),(-3158),293,1610,2255,5203,8654,57936]) (.tiny #[(-22041),(-41901),(-40778),(-40778),(-39655),(-36099),(-34977),(-34977),(-33854),(-30297),(-29175),(-29175),(-28052),(-24495),5802]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart05efeaad9a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte3fc18e21f
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,19,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner1,false,(Array.replicate 22 #[(-931),(-665),(-399),(-133),133,399,665,931]),(-146),(-1064),2^60⟩,⟨EasternCensus.owner1,true,(Array.replicate 22 #[(-189),(-135),(-81),(-27),27,81,135,189]),(-156),54,2^60⟩),(⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-924),(-660),(-396),(-132),132,396,660,924]),(-95),(-16),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-189),(-135),(-81),(-27),27,81,135,189]),(-105),674,2^60⟩)),((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-50),6144,2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-5348),(-3820),(-2292),(-764),764,2292,3820,5348]),(-58),1528,2^60⟩),(⟨EasternCensus.owner31,false,(Array.replicate 8 #[(-2261),(-1615),(-969),(-323),323,969,1615,2261]),(-44),(-3876),2^60⟩,⟨EasternCensus.owner31,true,(Array.replicate 8 #[(-1442),(-1030),(-618),(-206),206,618,1030,1442]),(-46),(-2060),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[949296,939847,944396,948945,950993,955543,960092,962140],#[(-988983),(-984433),(-982385),(-977836),(-973287),(-968737),(-966689),(-962140)],#[(-9099),(-4549),0,2048,6597,11147,13195,19339]],(-18),(-29345),2^60⟩,⟨EasternCensus.owner34,true,#[#[0,2048,0,806,1166,806,1613,9160],#[0,806,0,806,447,806,1613,(-435)],#[53929,0,(-2048),0,2048,0,(-3290),(-1242)]],(-28),(-1678),2^60⟩),(⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-1988),(-1420),(-852),(-284),284,852,1420,1988]),(-61),4660,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-1442),(-1030),(-618),(-206),206,618,1030,1442]),(-61),3802,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-32),8192,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-26),(-4096),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-4326),(-3090),(-1854),(-618),618,1854,3090,4326]),(-35),(-3408),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-3514),(-2510),(-1506),(-502),502,1506,2510,3514]),(-49),4548,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner61,false,#[#[839583,827295,823199,823447,824057,867119,724895,679839],#[379794,375698,363410,396844,398627,301970,265106,335402]],(-2),1207089,2^60⟩,⟨EasternCensus.owner61,true,#[#[0,(-4096),(-8192),(-15969),(-15609),37709,(-77409),6652],#[(-3427),(-11204),(-15300),(-19396),(-31684),(-52164),(-80836),0]],(-4),(-15300),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-4326),(-3090),(-1854),(-618),618,1854,3090,4326]),(-35),1942,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-3514),(-2510),(-1506),(-502),502,1506,2510,3514]),(-35),2058,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-4326),(-3090),(-1854),(-618),618,1854,3090,4326]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-3514),(-2510),(-1506),(-502),502,1506,2510,3514]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[293147,360731,416027,459035,489755,508187,514331,548366],#[(-213809),(-146225),298375,241035,155706,16834,35266,41410]],(-26),555741,2^60⟩,⟨EasternCensus.owner65,true,#[#[0,67584,254689,165888,208896,308047,258048,264192],#[0,(-196608),(-141312),117575,54609,(-49152),(-43008),0]],(-26),221184,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[7820,(-5002),(-8653),(-16845),(-18281),0,8192,17646],#[(-18963),(-18157),124,63308,60635,(-1312),(-4963),(-13155)]],(-14),(-9965),2^60⟩,⟨EasternCensus.owner67,true,#[#[2059,0,(-8192),(-16384),(-12051),4402,12594,20786],#[(-20786),(-12594),3859,12051,16384,8192,0,(-2059)]],(-14),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-98304),(-73728),(-65536),(-16291),(-32768),(-24576),0,8192],#[(-114688),(-90112),(-81920),(-57344),(-49152),(-40960),(-16384),(-8192)],#[(-57344),(-32768),(-24576),0,8192,16384,40960,49152]],(-28),(-57344),2^60⟩,⟨EasternCensus.owner68,true,#[#[39272,31080,18032,3891,(-1319),(-14367),13049,0],#[83811,69670,56622,48430,35381,21241,13049,0],#[35381,21241,8192,0,(-11158),(-27189),(-35381),(-48430)]],(-14),68704,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-11276),(-10508),(-8537),(-6799),(-5832),(-5832),(-3093),(-2123)],#[46289,(-3709),(-1970),0,1736,1736,2706,60625],#[9031,0,1736,4188,5445,5445,6412,23373]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[38458,39461,40968,42883,42975,42975,45486,45990],#[0,(-50086),(-48579),(-47071),(-45569),(-45569),(-45064),(-42554)],#[7623,(-1503),0,1507,3015,3015,3514,17155]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner72,false,#[#[15829,17708,18621,19535,21071,22858,23241,24777],#[0,(-25056),(-24143),(-8783),(-8107),(-20437),(-18650),14694],#[(-7029),(-5242),(-3706),(-2792),(-1536),0,914,7445]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1653),0,683,1365,2686,4008,4008,5704],#[8900,(-3700),(-3018),(-413),0,0,1321,19019],#[926876,928197,930576,930576,931215,932537,942853,936408]],(-21),935491,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-12430),0,24576,24576,0,(-24576),(-24576),(-1708)],#[(-150092),(-100940),(-76364),0,(-53496),(-53496),(-78072),(-102648)]],(-19),(-75000),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-12766),(-24576),0,0,(-3668),(-3668),(-28244)],#[(-4695),0,49152,73728,73728,49152,49152,45484]],(-21),48556,2^60⟩),(⟨EasternCensus.owner75,false,#[#[7303,0,10240,0,19,10259,6897,13343],#[(-13343),(-6897),(-10259),(-19),0,(-10240),0,6674]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-7135),3105,(-7135),(-7725),2515,(-7725),2515],#[(-10240),0,(-10240),0,(-590),(-10830),(-590),(-7725)]],(-14),(-7725),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[24666,2138,(-22938),(-21387),(-20976),(-22528),4980,0],#[0,0,22759,20976,21387,26465,1516,(-24666)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-818263),(-1085521),(-1111340),(-1109470),(-1109378),(-1110929),(-1088401),(-1110929)],#[1159105,1088401,1110929,1109378,1110646,1113947,1090085,1169488]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[(-20480),(-40960),(-20480),0,(-1172),3298,23778,44258],#[(-64738),(-44258),(-23778),(-19308),(-20480),0,20480,0]],(-14),(-20480),2^60⟩,⟨EasternCensus.owner77,true,#[#[37290,16810,(-42629),4597,4651,0,20035,46361],#[(-62663),(-42183),(-22149),(-26800),0,20480,0,(-59438)]],(-14),(-22149),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[825979,826155,838443,832212,830183,842471,840965,832019],#[8946,0,(-1506),10782,10801,2522,14810,28964]],(-14),840965,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-6401),0,12288,0,(-590),11698,(-590),(-1838)],#[399060,415253,385524,397812,399270,384934,417260,403623]],(-14),397222,2^60⟩),(⟨EasternCensus.owner79,false,#[#[3617,(-14815),(-33247),(-34836),(-36864),(-18432),0,32095],#[(-36864),(-18432),0,18432,16404,14815,(-3617),(-22049)]],(-14),(-18432),2^60⟩,⟨EasternCensus.owner79,true,#[#[86729,73728,55296,0,32096,74843,32096,97964],#[0,18432,0,32096,50528,32096,(-23200),(-36201)]],(-14),50528,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[(-14336),(-5568),(-31758),(-51256),(-50580),(-28052),(-4052),0],#[0,4052,28052,50580,51256,31758,5568,14336]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-787079),(-980609),(-998050),(-1026722),(-1025453),(-1002429),(-978660),(-776324)],#[975901,978660,1002429,1025453,1026722,998050,980609,986019]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[151648,(-15808),(-34427),(-65147),(-64472),(-33752),(-13225),14336],#[(-14336),14108,33752,64472,65147,34427,15808,0]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1449710,1280756,1260275,1230992,1232572,1263292,1282705,1310041],#[0,27335,46748,77468,79048,49766,29285,10118]],(-14),1310040,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[136345,152729,136345,149206,138173,90834,80399,64015],#[72330,55946,45510,58371,(-12861),0,(-16384),0]],(-14),136344,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-81920),(-65536),(-49152),(-65536),18274,0,16384,5949],#[0,(-10435),5949,55101,71485,55101,71485,87869]],(-14),5949,2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-37102),15934,16007,(-36308),(-11732),0,0,(-37102),(-12526),(-238),556,261654,(-11732),556,(-61678),(-24814),(-238),840706,839954,619102,12844,(-11732),(-61678),411459,836307,1149782,1149031,832169,25132,9414,0,(-36308),829992,1143467,37420,826265,401676,2572,(-64742),245104,604992,822078,821419,603865,12844,0,0,(-73172),243782,395212,556,242814,11139,0,0,(-110036),(-73172),(-6719),(-7004),0,(-48596),0],#[0,0,(-4351),89076,68310,(-61626),(-86202),0,0,79777,498118,694837,674827,(-49338),(-49338),(-60832),(-110778),(-73914),984028,1243122,1221532,947790,(-24762),(-36256),0,664153,1256130,(-49338),1588406,(-12474),705472,95557,(-2767),(-98490),1251843,1605709,1584118,1214778,702126,90742,(-139648),(-123066),954704,1212181,(-37050),(-24762),(-24762),0,0,(-147642),(-110778),656291,(-61626),430164,(-49338),0,0,(-184506),(-147642),50013,28889,0,(-86202),0],7,(-7),(-45710)⟩
def bank20:Tariff:=.frozen ⟨#[19,39,59],5,3⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114742,140339,257250,157634,1442146,185397,513470,396252,1442142,166849,3118080,157633,1442146,844343,929944,192419,282973,208787,3325952,964774,590734,(-986869),4887552,451509,1442148,879706,1442147,(-831953),6974464,1442144,1442146,465884,313746,591690,6773760,32768,390183,448476,4849664,32768,5152768,32768,994399,1442147,1442145,32768,7275520,185397,1442149,453073,1442149,32768,1791224,538445,4963328,1442145,1442145,32768,8881152,32768,531336,1554418,1442146],#[0,0,1919957,1528451,1529276,1927123,2858496,0,0,1528015,886603,598385,599964,889779,1542941,2898773,1916778,887045,356877,131072,131072,358115,892335,1960582,1529619,598809,131072,0,0,131072,600759,1541581,1531140,599484,131072,0,0,131444,601700,1541054,1919178,891546,358813,131390,131444,361823,896836,0,0,1550327,894341,601227,602549,897513,1560685,0,0,2855172,1946681,1545002,1545471,0,2914111,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank18,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[5,7],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446743521806254079,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 6809020424119123580
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,266⟩,⟨1,1,54⟩),(3,⟨1,1,264⟩,⟨1,1,54⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,1528⟩),(5,⟨1,1,646⟩,⟨1,1,412⟩),(7,⟨1,1,568⟩,⟨1,1,412⟩),(8,⟨1,1,4096⟩,⟨1,1,4096⟩),(9,⟨1,1,1236⟩,⟨1,1,1004⟩),(11,⟨1,1,1236⟩,⟨1,1,1004⟩),(13,⟨1,1,1236⟩,⟨1,1,1004⟩)]
theorem extraOK:∀i s:Cell,(i=7 → s≠31 ∧ s≠39) → chart.extra i s=true:=by
 have blocked7:∀s:Cell,s≠31 ∧ s≠39 → chart.extra 7 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠7 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h7
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq7) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m37,m37,m37,m37,m37,m37,m37,m38,m37,m37,m37,m2,m37,m37,m37,m37,m37,m37,m37,m3,m37,m37,m37,m4,m37,m37,m37,m37,m37,m5,m37,m37,m37,m37,m37,m7,m37,m37,m37,m8,m37,m9,m37,m37,m37,m37,m37,m10,m37,m37,m37,m37,m37,m37,m37,m11,m37,m37,m37,m12,m37,m37,m37,m37]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 266 #[0,(-931),(-1862),(-2793),(-3724),(-4655),(-5586),(-6517),(-7448),(-8379),(-9310),(-10241),(-11172),(-12103),(-13034),(-13965),(-14896),(-15827),(-16758),(-17689),(-18620),(-19551),(-20482)]) (.straight 1 54 #[0,(-189),(-378),(-567),(-756),(-945),(-1134),(-1323),(-1512),(-1701),(-1890),(-2079),(-2268),(-2457),(-2646),(-2835),(-3024),(-3213),(-3402),(-3591),(-3780),(-3969),(-4158)]) rfl rfl rfl EasternCensus.covers1,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 264 #[0,(-924),(-1848),(-2772),(-3696),(-4620),(-5544),(-6468),(-7392),(-8316),(-9240),(-10164),(-11088),(-12012),(-12936)]) (.straight 1 54 #[0,(-189),(-378),(-567),(-756),(-945),(-1134),(-1323),(-1512),(-1701),(-1890),(-2079),(-2268),(-2457),(-2646)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 1528 #[0,(-5348),(-10696),(-16044),(-21392),(-26740),(-32088),(-37436),(-42784)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 646 #[0,(-2261),(-4522),(-6783),(-9044),(-11305),(-13566),(-15827),(-18088)]) (.straight 1 412 #[0,(-1442),(-2884),(-4326),(-5768),(-7210),(-8652),(-10094),(-11536)]) rfl rfl rfl EasternCensus.covers31,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[(-39687),(-49136),(-44587),(-42538),(-37990),(-33440),(-31392),(-26843),(-22294),(-20245),(-15696),(-11147),(-6597),(-4549),0]) (.tiny #[0,806,0,806,0,806,447,(-435),1612,(-435),371,731,371,1178,8725]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 568 #[0,(-1988),(-3976),(-5964),(-7952),(-9940),(-11928),(-13916)]) (.straight 1 412 #[0,(-1442),(-2884),(-4326),(-5768),(-7210),(-8652),(-10094)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1236 #[0,(-4326),(-8652),(-12978),(-17304),(-21630),(-25956)]) (.straight 1 1004 #[0,(-3514),(-7028),(-10542),(-14056),(-17570),(-21084)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1236 #[0,(-4326),(-8652),(-12978),(-17304),(-21630)]) (.straight 1 1004 #[0,(-3514),(-7028),(-10542),(-14056),(-17570)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 1236 #[0,(-4326),(-8652),(-12978),(-17304)]) (.straight 1 1004 #[0,(-3514),(-7028),(-10542),(-14056)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-212992),(-188416),(-180224),(-155648),(-147456),(-139264),(-114688),(-106496),(-81920),(-73728),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[123083,108942,95894,87702,73561,60513,52321,39272,25132,16940,3891,(-1319),(-14367),13049,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[35013,(-14985),(-14217),(-12478),(-10508),(-9541),(-9541),(-7802),(-5832),(-4096),(-4096),(-3126),(-387),583,58502]) (.tiny #[38458,(-11628),(-10625),(-9118),(-7611),(-7111),(-7111),(-5604),(-4096),(-2594),(-2594),(-2089),421,926,3436]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[15829,(-9227),(-8314),(-6435),(-5522),(-4608),(-3072),(-1816),(-902),634,2421,2804,4340,6127,39471]) (.tiny #[7247,(-5353),(-4671),(-3018),(-2335),(-1653),(-332),308,990,2686,4007,4008,5329,7025,24723]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharte3fc18e21f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc91f76fe61
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,23,29,35,39,41,47,49,55,59},#[0,0,0,0,0,0,0,39,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,16,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-42),(-30),(-18),(-6),6,18,30,42]),(-95),488,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-42),(-30),(-18),(-6),6,18,30,42]),(-105),548,2^60⟩),(⟨EasternCensus.owner9,false,(Array.replicate 8 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-56),(-4096),2^60⟩,⟨EasternCensus.owner9,true,(Array.replicate 8 #[3073,2195,1317,439,(-439),(-1317),(-2195),(-3073)]),(-54),878,2^60⟩)),((⟨EasternCensus.owner26,false,(Array.replicate 8 #[(-5418),(-3870),(-2322),(-774),774,2322,3870,5418]),(-54),(-1548),2^60⟩,⟨EasternCensus.owner26,true,(Array.replicate 8 #[(-6391),(-4565),(-2739),(-913),913,2739,4565,6391]),(-56),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[55,(-2048),0,229,457,6601,11490,46943],#[(-21730),(-15586),(-13538),17170,35318,(-457),(-229),0],#[(-19224),(-14336),(-8192),(-6144),0,2048,2277,2505]],(-18),(-19225),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-6886),(-4838),(-6886),(-4838),(-4141),(-3443),0,(-2048)],#[(-4141),(-2093),(-2746),(-698),0,698,2746,698],#[(-4838),(-5491),(-3443),(-2746),153093,0,(-2048),1685]],(-28),(-6189),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-4053),(-2895),(-1737),(-579),579,1737,2895,4053]),(-61),7905,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-2044),(-1460),(-876),(-292),292,876,1460,2044]),(-61),4748,2^60⟩),(⟨EasternCensus.owner41,false,#[#[(-24576),(-28672),(-32768),(-36864),(-40960),(-45056),(-49152),(-53248)],#[24576,20480,16384,12288,13494,4096,0,(-4096)],#[(-319253),(-282989),(-327445),(-331541),(-335637),(-339733),(-343829),(-347925)]],(-24),(-368405),2^60⟩,⟨EasternCensus.owner41,true,#[#[7249,0,(-7249),(-14498),32763,(-28997),20030,(-43495)],#[94240,86990,79741,72492,96982,57994,50744,43495],#[36246,28997,21748,92495,7249,0,(-1326),(-14498)]],(-12),91086,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-5908),(-4220),(-2532),(-844),844,2532,4220,5908]),(-35),(-5216),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-3906),(-2790),(-1674),(-558),558,1674,2790,3906]),(-49),4884,2^60⟩),(⟨EasternCensus.owner59,false,#[#[(-16262),(-12288),(-16384),(-20480),(-8192),(-4096),0,17627],#[(-20480),(-16384),(-4096),0,(-4096),(-8192),(-4218),(-8314)]],(-12),(-20480),2^60⟩,⟨EasternCensus.owner59,true,#[#[440300,436204,471629,433791,446079,450175,446079,458818],#[(-12288),(-8192),(-12288),35527,35176,0,1683,(-2413)]],(-14),437887,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5971),(-4265),(-2559),(-853),853,2559,4265,5971]),(-35),1707,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-3969),(-2835),(-1701),(-567),567,1701,2835,3969]),(-35),1993,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5908),(-4220),(-2532),(-844),844,2532,4220,5908]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-3906),(-2790),(-1674),(-558),558,1674,2790,3906]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-289092),(-221508),(-166212),(-123204),0,(-24186),(-67908),(-44703)],#[127050,(-548064),(-492768),(-197515),225868,31698,(-377402),(-371258)]],(-26),(-439167),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-251904),(-184320),(-129024),(-30732),(-30720),0,18432,24576],#[(-221184),(-153600),183282,(-55296),(-24576),(-6144),0,55296]],(-26),24576,2^60⟩),(⟨EasternCensus.owner67,false,#[#[197090,185127,193319,185127,186822,202129,210321,233258],#[(-33386),(-25194),(-9887),50792,50798,(-8192),0,(-8192)]],(-14),185127,2^60⟩,⟨EasternCensus.owner67,true,#[#[14922,13203,9433,1241,0,10071,18263,22774],#[(-80975),(-85524),(-68029),2356,0,(-76693),(-80464),(-82183)]],(-14),(-67261),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-77378),(-52802),(-24576),0,17144,45371,69947,98173],#[77378,105605,130181,158407,182983,200127,228354,252930],#[(-150975),(-122749),(-98173),(-69947),(-7301),(-28226),0,24576]],(-28),180092,2^60⟩,⟨EasternCensus.owner68,true,#[#[135859,131666,123474,115282,107090,169716,165523,157331],#[(-482720),(-490912),(-495105),(-474452),(-511489),(-519681),(-523873),(-532065)],#[0,(-8192),(-12385),(-4193),35738,(-36961),(-41153),(-49345)]],(-14),(-396207),2^60⟩),(⟨EasternCensus.owner70,false,#[#[808340,809969,812263,815724,815736,815736,818508,820838],#[744892,744892,747187,751153,752289,752289,753431,756203],#[(-8344),(-8344),(-6014),(-3242),0,(-948),231,36294]],(-21),1563776,2^60⟩,⟨EasternCensus.owner70,true,#[#[324314,65958,67679,69899,69911,69911,71633,73354],#[(-20714),(-73497),(-71775),(-70054),(-68392),(-68392),(-67822),0],#[7403,(-5615),(-3953),11619,14567,(-510),0,28033]],(-21),0,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-278413),(-253876),(-229300),(-217012),(-217012),(-229300),(-253876),(-268430)],#[(-49113),(-24537),0,113868,12288,0,(-24576),(-61440)]],(-7),(-264589),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-24576),12288,36864,49152,90843,36864,24576,0],#[(-61440),(-24576),0,187090,12288,0,(-24576),(-36864)]],(-21),13824,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-10282),(-6433),(-5538),(-3677),(-2542),(-895),0,4062],#[636126,619256,620151,624213,637541,626755,627890,683210],#[526771,527906,531968,532864,534510,535646,537506,573771]],(-21),1156726,2^60⟩,⟨EasternCensus.owner72,true,#[#[852887,855044,856663,856476,858095,860064,860064,861684],#[0,(-187),1432,16628,5021,5021,6990,50140],#[(-7177),(-5208),(-3589),(-1969),(-1384),0,8120,13454]],(-21),862515,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-40279),(-6531),18045,24576,108428,0,(-25958),(-1382)],#[(-485717),(-441975),(-417399),(-338714),(-338318),(-417399),(-443357),(-436825)]],(-19),(-415709),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-73728),(-24576),0,0,(-24576),(-24576),(-49152)],#[(-126624),(-150686),(-118454),1116,0,(-118454),(-118454),(-143030)]],(-21),(-139958),2^60⟩),(⟨EasternCensus.owner75,false,#[#[482611,466438,476678,466438,475115,497269,507509,517749],#[(-5703),4537,26691,36931,45608,35368,45608,35368]],(-14),512046,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-19907),(-30147),(-19907),(-28117),(-28654),(-20480),(-10240),0],#[0,10240,20480,28654,28117,19907,30147,19907]],(-14),0,2^60⟩)),((⟨EasternCensus.owner76,false,#[#[912320,940515,912320,917280,918415,916940,945135,916940],#[759701,685405,707933,706458,707593,713608,690026,806785]],(-14),1624873,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22540),2170,(-22540),(-21065),(-21053),(-22528),5667,(-22528)],#[75181,0,22528,21053,21065,22540,12,95895]],(-14),0,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-35264),(-37121),(-24833),(-30428),(-18140),(-5852),(-12288),0],#[0,12288,5852,18140,30428,24833,37121,74804]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-16392),0,12288,0,(-519),11769,8953,7234],#[(-10475),(-12193),(-15009),(-2721),0,(-15528),864,13152]],(-14),(-3241),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[239652,221220,212775,194343,173270,228566,246998,282498],#[(-52655),(-34223),47384,39505,21073,0,(-8446),(-26878)]],(-14),212774,2^60⟩,⟨EasternCensus.owner79,true,#[#[28893,0,(-18432),(-45399),(-26967),(-8535),9897,(-8535)],#[18432,0,18432,36864,55296,36864,9897,(-8535)]],(-14),9897,2^60⟩),(⟨EasternCensus.owner81,false,#[#[868262,839590,810918,792356,793492,816020,844692,843643],#[576435,575386,604058,626586,627721,609160,580488,551816]],(-14),1420077,2^60⟩,⟨EasternCensus.owner81,true,#[#[75894,47222,28179,(-493),0,28672,50719,49266],#[1453,0,22047,50719,51212,22540,3497,(-25175)]],(-14),50719,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[7071,25527,(-1136),(-31856),(-30720),0,30720,245784],#[545234,568669,599389,630109,631244,600524,573862,592318]],(-14),599388,2^60⟩,⟨EasternCensus.owner82,true,#[#[850715,844809,814776,786854,787439,818159,848306,1039009],#[(-53270),(-30147),0,30720,31305,3383,(-26650),(-32556)]],(-14),818159,2^60⟩),(⟨EasternCensus.owner83,false,#[#[0,(-16384),0,(-16384),(-32768),(-81920),7084,(-60255)],#[60255,65536,81920,65536,16384,0,67339,0]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-65536),(-81920),(-65536),(-16384),0,(-16384),0,5281],#[0,5281,21665,5281,54433,70817,87201,70817]],(-14),5281,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.one ⟨#[39,59],(-2),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank25:Tariff:=.one ⟨#[49],(-3),(-7)⟩ 24
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140300,270752,159526,486099,186376,2048000,397040,1041283,167941,3118080,158726,576970,1041283,1041284,1041283,1041286,1041283,1246048,932660,1041283,1041283,4887552,374446,577197,1041282,1041284,1041283,6974464,1041283,1041284,466654,1041283,582655,6773760,32768,1041283,449264,4849664,32768,5152768,32768,1041286,1343905,1041283,32768,7275520,186376,3088384,442957,1041286,32768,1813433,529261,4963328,1041283,1041283,32768,8881152,32768,1041283,1041284,1041284],#[0,0,1928544,1531473,1534430,1928739,2857494,0,0,1529355,885210,597015,597027,888594,1543605,2881231,0,885783,354755,131072,131072,356987,891458,1954836,1532357,597015,131072,0,0,131072,600512,1553072,1535611,598151,131072,0,0,131084,601648,0,1946812,890885,358229,131072,131084,361631,934969,0,0,1562347,893749,601636,602220,897228,1605109,0,0,2885600,1972162,1578557,1579154,1972355,2926392,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,bank25,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,16140901064495857663,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114862883576938108
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,12⟩,⟨1,1,12⟩),(4,⟨1,1,(-6144)⟩,⟨1,1,(-878)⟩),(5,⟨1,1,1548⟩,⟨1,1,1826⟩),(7,⟨1,1,1158⟩,⟨1,1,584⟩),(9,⟨1,1,1688⟩,⟨1,1,1116⟩),(11,⟨1,1,1706⟩,⟨1,1,1134⟩),(13,⟨1,1,1688⟩,⟨1,1,1116⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠61) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠61 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m39,m39,m39,m39,m39,m39,m39,m36,m39,m39,m39,m2,m39,m39,m39,m39,m39,m39,m39,m40,m39,m39,m39,m4,m39,m39,m39,m39,m39,m5,m39,m39,m39,m39,m39,m7,m39,m39,m39,m8,m39,m9,m39,m39,m39,m39,m39,m10,m39,m41,m39,m39,m39,m39,m39,m11,m39,m39,m39,m12,m39,m39,m39,m39]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 12 #[0,(-42),(-84),(-126),(-168),(-210),(-252),(-294),(-336),(-378),(-420),(-462),(-504),(-546),(-588)]) (.straight 1 12 #[0,(-42),(-84),(-126),(-168),(-210),(-252),(-294),(-336),(-378),(-420),(-462),(-504),(-546),(-588)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-6144) #[0,21504,43008,64512,86016,107520,129024,150528,172032]) (.straight 1 (-878) #[0,3073,6146,9219,12292,15365,18438,21511,24584]) rfl rfl rfl EasternCensus.covers9,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1548 #[0,(-5418),(-10836),(-16254),(-21672),(-27090),(-32508),(-37926),(-43344)]) (.straight 1 1826 #[0,(-6391),(-12782),(-19173),(-25564),(-31955),(-38346),(-44737),(-51128)]) rfl rfl rfl EasternCensus.covers26,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-21675),(-23778),(-21730),(-21501),(-21273),(-15129),(-13081),(-6937),(-2048),0,228,457,6601,11490,46943]) (.tiny #[(-11027),(-8979),(-11027),(-8979),(-9632),(-7584),(-6887),(-6189),(-4141),(-6188),(-4140),(-3443),(-2745),698,(-1350)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 1158 #[0,(-4053),(-8106),(-12159),(-16212),(-20265),(-24318),(-28371)]) (.straight 1 584 #[0,(-2044),(-4088),(-6132),(-8176),(-10220),(-12264),(-14308)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-4096) #[0,(-24576),0,(-319253)]) (.tiny #[101489,94239,86990,79741,72492,65243,57993,50744,43495,36246,28997,21747,14498,7249,0]) rfl rfl rfl EasternCensus.covers41,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 1688 #[0,(-5908),(-11816),(-17724),(-23632),(-29540),(-35448)]) (.straight 1 1116 #[0,(-3906),(-7812),(-11718),(-15624),(-19530),(-23436)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers59,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1706 #[0,(-5971),(-11942),(-17913),(-23884),(-29855)]) (.straight 1 1134 #[0,(-3969),(-7938),(-11907),(-15876),(-19845)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1688 #[0,(-5908),(-11816),(-17724),(-23632)]) (.straight 1 1116 #[0,(-3906),(-7812),(-11718),(-15624)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[0,24576,52802,77378,94522,122749,147325,175551,200127,217271,245498,270074,298300,322877,351103]) (.tiny #[(-346861),(-355053),(-359246),(-367438),(-375630),(-383822),(-388015),(-396207),(-404399),(-412591),(-416783),(-424975),(-362350),(-366542),(-374734)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[1553232,1553232,1554861,1557155,1559450,1560628,1560628,1562923,1565694,1568025,1568025,1569167,1571939,1574269,1577041]) (.tiny #[303600,45244,(-7539),(-5818),(-4096),(-3586),(-3586),(-1864),(-143),1519,1519,2089,3811,5532,73354]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[625844,608974,609869,613718,614613,616473,617608,619256,620151,624213,625348,626755,627890,631952,687272]) (.tiny #[852887,852700,854319,856476,856289,857908,859527,859877,861496,863116,865085,865085,866705,868674,911824]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.ordinary 25 bank25,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartc91f76fe61
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart62375109c7
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,49,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,16,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-64),(-7168),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-68),2195,2^60⟩),(⟨EasternCensus.owner34,false,#[#[13171,15805,18439,28731,28731,26342,28976,31610],#[(-13171),(-10537),(-7903),(-5268),(-2634),0,2634,5268],#[(-18439),(-15219),(-13171),(-10537),(-7316),(-5268),(-2634),0]],(-18),4682,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-189731),(-189731),(-191779),(-189731),(-173188),(-191779),(-189731),(-189731)],#[189731,187683,187683,227472,187683,187683,189731,187683],#[0,0,2048,0,2048,2048,0,2048]],(-28),(-2048),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-24087),(-17205),(-10323),(-3441),3441,10323,17205,24087]),(-32),10978,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-26),(-106),2^60⟩),(⟨EasternCensus.owner59,false,#[#[(-287607),(-284904),(-289000),(-296783),(-292687),(-245746),(-276303),(-267525)],#[(-11305),983,5079,35799,5079,(-2703),0,(-4096)]],(-12),(-287608),2^60⟩,⟨EasternCensus.owner59,true,#[#[2976,(-4096),0,(-1393),(-410),3686,(-410),3686],#[(-956867),(-952771),(-956867),(-905448),(-951788),(-953181),(-949085),(-922815)]],(-14),(-953181),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner65,false,#[#[(-540465),(-540290),(-623848),(-543976),(-550120),(-453864),(-525544),(-519400)],#[520707,(-147456),(-92160),222304,136288,0,6144,12288]],(-26),(-513256),2^60⟩,⟨EasternCensus.owner65,true,#[#[0,0,55296,174665,129024,159744,178176,184320],#[(-165888),(-98304),(-43008),0,30720,49152,55296,86016]],(-26),239616,2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-518417),(-532098),(-523906),(-532098),(-533947),(-525544),(-517352),(-507940)],#[(-22938),(-14746),(-6343),1849,0,(-8192),0,(-8192)]],(-14),(-532098),2^60⟩,⟨EasternCensus.owner67,true,#[#[12698,12698,12475,(-983),0,8192,16384,14547],#[(-6355),(-8192),0,85041,86025,983,(-4506),9055]],(-14),8192,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-102303),(-77727),(-65638),0,(-16486),(-4397),20179,32268],#[(-36665),(-12089),0,24576,49152,61241,85817,97906],#[(-36665),(-12089),0,24576,72991,61241,85817,97906]],(-28),89612,2^60⟩,⟨EasternCensus.owner68,true,#[#[52031,43839,32768,24576,16384,8192,0,(-8192)],#[(-1116781),(-1124973),(-1136044),(-1089045),(-1155307),(-1179883),(-1188075),(-1196267)],#[27455,19263,8192,0,(-24576),(-35647),(-43839),(-52031)]],(-14),(-1119660),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[59146,0,0,983,0,0,0,79228],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[164837,164837,164837,164837,164837,164837,164837,164837],#[(-40946),(-40946),(-40946),(-40946),(-39963),(-40946),(-40946),18200],#[(-109800),(-127986),(-127986),(-109800),(-109800),(-127986),(-127986),(-109800)]],(-21),1,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[14879,39455,57007,99429,90650,57007,32431,0],#[(-54416),(-36864),54731,0,0,(-12288),(-36864),(-73728)]],(-7),16415,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-114501),(-77637),(-53061),(-40773),0,(-50428),(-62716),(-87292)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-46519)]],(-21),(-85756),2^60⟩),(⟨EasternCensus.owner72,false,#[#[51657,51657,51657,51657,51657,51657,51657,51657],#[27443,(-7127),(-7127),6144,0,(-7127),(-7127),48508],#[(-6390),(-6390),(-6390),(-6390),(-6390),(-6390),0,13692]],(-21),42748,2^60⟩,⟨EasternCensus.owner72,true,#[#[81435,81435,81435,81435,81435,81435,81435,81435],#[(-64744),(-86043),(-86043),(-86043),(-86043),(-86043),(-86043),(-58600)],#[0,0,0,0,983,0,0,0]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-693041),(-647400),(-622824),(-622824),(-647400),(-647400),(-647400),(-671976)],#[(-49152),0,24576,132555,0,0,120267,(-24576)]],(-19),(-644328),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),0,21065,45641,45641,21065,(-3511),(-28087)],#[(-1317555),(-1300352),(-1262259),(-1237683),(-1237683),(-1262259),(-1286835),(-1311411)]],(-21),(-1262698),2^60⟩),(⟨EasternCensus.owner75,false,#[#[9655,0,33014,0,0,10240,20480,30720],#[(-704305),(-694065),(-683825),(-673585),(-673585),(-683825),(-673585),(-657736)]],(-14),(-673585),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-263400),(-268698),(-262815),(-273055),(-273055),(-262815),(-265448),(-263400)],#[585,2633,0,10240,10240,0,5883,585]],(-14),(-262815),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[208828,186300,163772,170981,170981,163772,192444,492856],#[82739,0,22528,15319,15319,22528,0,(-22528)]],(-14),186300,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,7209,7209,0,22528,0],#[54081,(-28658),(-6130),(-13339),(-13339),(-6130),(-28658),54081]],(-14),(-6130),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-24576),(-12288),0,(-12288),(-12288),0,12288,18171],#[(-5883),0,12288,24576,26624,12288,24576,36864]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-276712),(-286106),(-273818),(-286106),(-286106),(-273818),(-286106),(-276712)],#[(-7346),0,(-12288),0,0,(-12288),0,(-9394)]],(-14),(-286106),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[18432,0,(-9690),(-28122),(-28122),(-14660),15182,38930],#[(-1529372),(-1499529),(-1481097),(-1363189),(-1467636),(-1486068),(-1495758),(-1514190)]],(-14),(-1495758),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-465678),(-493800),(-512232),(-512232),(-564278),(-508982),(-490550),(-508982)],#[57654,(-3250),52046,70478,211362,18432,0,(-18432)]],(-14),(-493800),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-19661),9011,(-15565),(-48333),(-48333),(-19661),9011,0],#[0,(-9011),19661,48333,48333,30966,(-9011),21065]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[159102,168113,139441,110769,110769,139441,168113,159102],#[(-132533),(-141544),(-112872),(-84200),(-84200),(-112872),(-141544),(-132533)]],(-14),26569,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[12932,18432,0,(-30720),(-30720),(-5161),18432,220540],#[(-200117),(-184552),(-160959),(-135400),(-135400),(-166120),(-184552),(-179052)]],(-14),(-166120),2^60⟩,⟨EasternCensus.owner82,true,#[#[165478,(-15565),(-33997),(-64717),(-64717),(-39158),(-15565),165478],#[0,15565,39158,64717,64717,33997,15565,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[106598,122982,106598,90214,64901,(-16384),0,(-16384)],#[65536,49152,65536,49152,0,(-57446),(-73830),(-57446)]],(-14),49152,2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-16384),0,16384,32768,30334,46718,30334],#[(-1103174),(-1119558),(-1103174),(-1105608),(-1089224),(-1072840),(-1055680),(-1072840)]],(-14),(-1072840),2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-2),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank25:Tariff:=.one ⟨#[49],(-3),(-7)⟩ 24
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,265655,155648,316389,183296,499920,392151,316389,164864,3118080,155648,316389,316389,960813,316389,1433797,316388,316390,316389,316389,316389,4887552,380109,316389,316389,1524525,316388,6974464,176947,316391,461783,316389,579789,6773760,32768,316389,444375,4849664,32768,5152768,32768,316390,1435495,316389,32768,7275520,183296,3088384,316389,1032220,32768,316391,528589,4963328,496599,316389,32768,8881152,32768,316389,316391,316391],#[0,0,1939397,1545011,1545994,1942030,2856294,0,0,1545011,896041,602112,602112,896041,1548697,2880870,0,896041,360448,131072,131072,360448,896041,1952563,1545011,602112,131072,0,0,131072,602112,1551155,1545011,602112,131072,0,0,131072,602112,1545011,1935305,896041,360448,131072,131072,360448,922419,0,0,1560193,896041,602112,602112,896041,1563443,0,0,2867353,1956146,1566076,1566076,1945593,2880870,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,bank25,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446743523953737727,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,16140901064495857663,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332751996
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-6144)⟩,⟨1,1,878⟩),(8,⟨1,1,6882⟩,⟨1,1,106⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠61) → (i=7 → s≠39) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠61 → chart.extra 19 s=true:=by decide +kernel
 have blocked7:∀s:Cell,s≠39 → chart.extra 7 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠7 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h7
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq7) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m42,m42,m42,m42,m42,m42,m42,m39,m42,m42,m42,m2,m42,m42,m42,m42,m42,m42,m42,m43,m42,m42,m42,m4,m42,m42,m42,m42,m42,m5,m42,m42,m42,m42,m42,m7,m42,m42,m42,m8,m42,m9,m42,m42,m42,m42,m42,m10,m42,m41,m42,m42,m42,m42,m42,m11,m42,m42,m42,m12,m42,m42,m42,m42]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-6144) #[0,21504,43008,64512,86016,107520,129024,150528,172032,193536]) (.straight 1 878 #[0,(-3073),(-6146),(-9219),(-12292),(-15365),(-18438),(-21511),(-24584),(-27657)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[0,2634,5268,7902,10536,13171,15805,18439,21073,23707,26342,28976,31610,34244,36878]) (.tiny #[0,(-2048),(-2048),(-4096),(-4096),(-2048),(-4096),(-4096),(-2048),(-4096),(-4096),(-2048),(-4096),(-2048),(-2048)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 6882 #[0,(-24087),(-48174),(-72261),(-96348)]) (.straight 1 106 #[0,(-371),(-742),(-1113),(-1484)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers59,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-138968),(-114392),(-102303),(-77727),(-65638),(-41062),(-16486),(-4397),20179,32268,56844,81420,93509,118085,130174]) (.tiny #[(-1064750),(-1072942),(-1084013),(-1092205),(-1103276),(-1127852),(-1136044),(-1147115),(-1155307),(-1163499),(-1171691),(-1179883),(-1188075),(-1196267),(-1204459)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,164837,123891,(-4095)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 0 #[0,51657,44530,38140]) (.straight 1 0 #[0,81435,(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart62375109c7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fe0c9b732
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[14763,10545,6327,2109,(-2109),(-6327),(-10545),(-14763)]),(-64),(-4279),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-14658),(-10470),(-6282),(-2094),2094,6282,10470,14658]),(-68),8330,2^60⟩),(⟨EasternCensus.owner25,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-58),0,2^60⟩,⟨EasternCensus.owner25,true,(Array.replicate 9 #[(-322),(-230),(-138),(-46),46,138,230,322]),(-56),(-322),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-11112),(-4968),(-2920),(-4968),3701,(-4968),0,4938],#[11112,17256,22193,27161,56888,27161,32129,27161],#[(-16049),(-5809),2048,8192,10240,8192,2048,0]],(-18),8192,2^60⟩,⟨EasternCensus.owner34,true,#[#[465251,464379,462331,464379,462331,461459,464379,465890],#[(-462098),(-460050),(-462098),(-462970),(-463842),(-465890),(-463842),(-465890)],#[0,2383,4431,3559,4431,3559,1511,3559]],(-28),0,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-14763),(-10545),(-6327),(-2109),2109,6327,10545,14763]),(-32),8314,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-26),4096,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[(-4096),0,(-4096),(-11928),(-19760),32920,(-35424),(-43256)],#[4096,8192,4096,(-3736),25402,(-19400),(-27232),(-35064)],#[31328,35424,31328,68395,24099,11811,0,(-4096)]],(-16),(-3736),2^60⟩,⟨EasternCensus.owner58,true,#[#[4096,0,3437,4096,1718,4096,0,3437],#[(-2778),659,(-3437),(-1059),659,(-2778),659,(-3437)],#[659,4096,659,5657,26137,659,4096,0]],(-14),1318,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-221336),(-153752),(-98456),(-24728),(-24728),0,(-152),23370],#[(-122880),(-55296),0,43008,241117,97250,115682,121826]],(-26),121674,2^60⟩,⟨EasternCensus.owner65,true,#[#[23937,3701,(-129024),(-73728),(-30720),0,18432,24576],#[(-67584),0,55296,98304,129024,147456,153600,208896]],(-26),178176,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[110871,94487,93615,85423,93615,101807,93615,101807],#[(-8192),0,(-8192),0,8192,0,91957,(-9064)]],(-14),93615,2^60⟩,⟨EasternCensus.owner67,true,#[#[6499,16384,8192,0,0,8192,16384,17256],#[(-515310),(-514438),(-506246),(-498054),(-418537),(-506246),(-502242),(-504553)]],(-14),(-498054),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-174673),(-150097),(-141905),(-117329),(-72425),(-84561),(-59985),(-51793)],#[174673,199249,207441,232017,256593,264785,289361,297553],#[(-521312),(-496736),(-488544),(-412890),(-439392),(-431200),(-406624),(-398432)]],(-28),(-275552),2^60⟩,⟨EasternCensus.owner68,true,#[#[106496,98304,90112,81920,73728,65536,57344,49152],#[8192,0,(-8192),(-16384),(-24576),(-32768),(-40960),(-49152)],#[0,(-8192),(-16384),(-24576),48361,(-40960),(-49152),(-57344)]],(-14),57344,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-648790),(-648790),(-648790),(-648790),(-648790),(-648790),(-648790),(-374693)],#[648790,648790,648790,648790,648790,648790,648790,713992],#[3670,(-20480),(-20480),0,(-20480),(-20480),(-20480),3670]],(-21),(-16384),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[(-639),(-65475),(-65475),(-65475),(-65475),(-65475),(-65475),0],#[3396,0,0,0,91,0,0,4035]],(-21),(-61379),2^60⟩),(⟨EasternCensus.owner71,false,#[#[35353,49152,61440,73728,73728,61440,90294,0],#[(-38375),(-26087),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),36889,2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,61440,73728,73728,73728,61440,36864],#[0,36864,61440,222695,73728,61440,36864,36864]],(-21),112128,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,40625],#[274,0,0,0,0,0,0,365]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[756371,756371,756371,756371,756371,756371,756371,756371],#[0,0,0,0,0,0,0,40899],#[443351,443443,443351,443351,443351,443351,443351,443990]],(-21),1204330,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-21707),0,24576,35485,35485,35485,10909,(-21616)],#[(-699645),(-650493),(-625917),(-625917),(-530250),(-683018),(-683018),(-672109)]],(-19),(-644461),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-73262),(-69196),(-20044),4532,4532,(-19628),(-27719),(-52295)],#[(-46384),(-41061),8091,32667,117425,8091,0,(-24160)]],(-21),(-16556),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[24089,3721,(-10240),0,0,34877,13941,24181],#[(-59539),(-49299),(-45598),(-35358),(-35358),(-25118),(-35358),(-49319)]],(-14),(-35358),2^60⟩,⟨EasternCensus.owner75,true,#[#[13576,3974,0,(-10240),(-10240),(-6266),3974,14214],#[(-24454),(-14214),(-3974),0,0,(-10240),(-14214),(-23816)]],(-14),(-10240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[306774,14336,(-8192),0,0,(-8192),20480,(-8192)],#[8192,(-14336),8192,0,0,8192,(-14336),75441]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,28672,0,8192,8192,0,22528,0],#[0,(-89412),(-66884),(-75076),(-75076),(-66884),(-89412),0]],(-14),(-66884),2^60⟩)),((⟨EasternCensus.owner77,false,#[#[31815,(-4694),8800,0,20480,8800,11426,31906],#[(-16120),4360,6986,(-4694),15786,6986,44032,0]],(-14),15786,2^60⟩,⟨EasternCensus.owner77,true,#[#[525591,505111,503266,514256,481640,502120,504655,525591],#[(-20480),0,2535,23015,2535,1389,(-456),(-20936)]],(-14),504655,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-4066),(-22254),(-9966),(-22254),(-15989),(-3701),0,(-3974)],#[0,(-3974),(-274),14062,18280,5992,18280,10220]],(-14),(-3975),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-11649),18351,(-11649),(-11649),639,(-11649),639],#[(-12288),0,(-12288),6144,0,(-12288),0,(-11649)]],(-14),(-11649),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[154675,136243,111058,92626,111058,121968,140491,158923],#[(-66296),(-47773),(-29341),(-18432),0,(-18432),159805,(-62048)]],(-14),92626,2^60⟩,⟨EasternCensus.owner79,true,#[#[18432,0,(-18432),(-73728),(-22406),(-19091),(-659),25732],#[(-73069),(-54637),(-36205),0,18432,0,(-55296),(-73728)]],(-14),(-55296),2^60⟩),(⟨EasternCensus.owner81,false,#[#[183894,(-28672),(-40960),(-57344),(-57344),(-40960),(-28672),(-44630)],#[44630,28672,40960,57344,57344,40960,28672,0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,16323,4035,(-12349),(-12349),4035,16323,229254],#[(-639),(-16323),(-4035),12349,12349,(-4035),(-16323),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[767970,759443,741011,716435,716435,741011,759443,768061],#[(-91),8527,26959,51535,51535,26959,8527,0]],(-14),767970,2^60⟩,⟨EasternCensus.owner82,true,#[#[187716,0,(-12288),(-43008),(-43008),(-12288),0,8892],#[(-8892),0,12288,43008,43008,12288,0,(-8253)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[41102,24718,0,(-16384),10118,(-46435),(-2900),(-87537)],#[103921,87537,62819,46435,32768,16384,0,(-24718)]],(-14),16384,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-22001),0,16384,32768,91014,26269,48270,64654],#[(-38385),(-16384),0,(-16384),(-6499),9885,31886,48270]],(-14),26269,2^60⟩)))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank20:Tariff:=.one ⟨#[39,59],(-2),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,262495,155786,939668,183296,495996,391168,598398,164864,3118080,155648,674726,939668,939671,(-493142),939667,939667,1247310,939669,586692,145408,4887552,939669,582728,939669,1731684,155587,6974464,939667,1597410,460800,939668,572796,6773760,32768,408576,443392,4849664,32768,5152768,32768,939668,939667,240316,32768,7275520,183296,1154277,422912,1026855,32768,1804777,521596,4963328,939669,450621,32768,8881152,32768,487759,939994,939668],#[0,0,1952371,1551958,1552050,1951502,2869361,0,0,1551774,897024,602112,602112,897024,1552234,2894025,1921853,897024,360448,131072,131072,360448,897024,1951807,1551684,602112,131072,0,0,131072,602112,1552326,1551684,602112,131072,0,0,131072,602112,1552326,1932763,897024,360448,131072,131072,360448,897024,0,0,1556023,897895,602112,602112,897024,1570754,0,0,2855833,1949326,1552049,1552050,1932197,2896569,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank20,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank28,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank30,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[],#[14],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,16140901064495857663,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709486079,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332817532
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-4218)⟩,⟨1,1,4188⟩),(5,⟨1,1,0⟩,⟨1,1,92⟩),(8,⟨1,1,4218⟩,⟨1,1,(-4096)⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠61) → (i=49 → s≠16) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠61 → chart.extra 19 s=true:=by decide +kernel
 have blocked49:∀s:Cell,s≠16 → chart.extra 49 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠49 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h49
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq49:i=49
 · subst i; exact blocked49 s (h49 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq49) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m44,m44,m44,m44,m44,m44,m44,m44,m44,m44,m44,m2,m44,m44,m44,m44,m44,m44,m44,m37,m44,m44,m44,m4,m44,m44,m44,m44,m44,m5,m44,m44,m44,m44,m44,m7,m44,m44,m44,m8,m44,m9,m44,m44,m44,m44,m44,m10,m44,m42,m44,m44,m44,m44,m44,m11,m44,m44,m44,m12,m44,m44,m44,m44]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-4218) #[0,14763,29526,44289,59052,73815,88578,103341,118104,132867]) (.straight 1 4188 #[0,(-14658),(-29316),(-43974),(-58632),(-73290),(-87948),(-102606),(-117264),(-131922)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 92 #[0,(-322),(-644),(-966),(-1288),(-1610),(-1932),(-2254),(-2576),(-2898)]) rfl rfl rfl EasternCensus.covers25,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,6144,8192,6144,12288,6144,11112,16049,22193,24241,22193,27161,22193,27161,32099]) (.tiny #[3153,2281,233,2281,233,(-639),(-1511),(-3559),(-1511),(-3559),(-4431),(-3559),(-4431),(-1511),0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 4218 #[0,(-14763),(-29526),(-44289),(-59052)]) (.straight 1 (-4096) #[0,14336,28672,43008,57344]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,4096,0,(-7832),(-15664),(-23496),(-31328),(-39160),(-35064),(-39160),(-46992),(-54824),(-62656),(-70488),(-78320)]) (.tiny #[1318,(-2778),659,(-3437),(-1060),659,(-2778),659,(-3437),(-1060),659,(-2778),659,(-3437),0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,24576,32768,57344,65536,90112,114688,122880,147456,155648,180224,204800,212992,237568,245760]) (.straight 1 (-8192) #[0,106496,114688,114688]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-648790),0,(-20480)]) (.straight 1 0 #[0,0,(-65475),(-65475)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,756371,756371,1199722]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart0fe0c9b732
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart839632b1cc
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,57,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-1106),(-790),(-474),(-158),158,474,790,1106]),(-95),(-120),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-1106),(-790),(-474),(-158),158,474,790,1106]),(-105),1460,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[2079,1485,891,297,(-297),(-891),(-1485),(-2079)]),(-62),297,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-4354),(-3110),(-1866),(-622),622,1866,3110,4354]),(-80),10574,2^60⟩)),((⟨EasternCensus.owner25,false,(Array.replicate 9 #[(-6048),(-4320),(-2592),(-864),864,2592,4320,6048]),(-56),(-6048),2^60⟩,⟨EasternCensus.owner25,true,(Array.replicate 9 #[(-5460),(-3900),(-2340),(-780),780,2340,3900,5460]),(-68),3900,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-310),(-3109),0,3401,5449,3401,2559,9911],#[(-341909),(-334829),(-328685),(-326637),(-300428),(-329527),(-322175),(-323017)],#[(-18432),(-8192),(-2048),0,165688,(-4697),(-2649),460]],(-18),(-342510),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-5720),(-4885),(-1670),(-835),0,2048,1417,3465],#[(-12651),(-10603),(-11234),28420,(-7184),(-6348),(-4300),(-3465)],#[20480,199682,20480,14336,12288,6144,0,(-631)]],(-28),(-9817),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-1470),(-1050),(-630),(-210),210,630,1050,1470]),(-61),3846,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-2555),(-1825),(-1095),(-365),365,1095,1825,2555]),(-61),5551,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[36463,26045,15627,5209,(-5209),(-15627),(-26045),(-36463)]),(-30),(-16740),2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-100352),(-71680),(-43008),(-14336),14336,43008,71680,100352]),(-38),94208,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-8309),(-5935),(-3561),(-1187),1187,3561,5935,8309]),(-35),(-7960),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩),(⟨EasternCensus.owner58,false,#[#[(-2844),(-6940),(-2844),32,0,4096,0,4096],#[2844,(-1252),(-13540),(-9444),(-6568),320239,(-2503),(-6599)],#[9444,13540,13508,16384,20480,16384,12288,0]],(-14),0,2^60⟩,⟨EasternCensus.owner58,true,#[#[322812,326618,327348,326618,327348,335297,339393,335297],#[(-348072),(-343976),(-343246),49138,(-336027),(-335297),(-331201),(-335297)],#[(-218323),(-210374),(-206278),(-176045),(-195795),(-205547),(-193259),(-189163)]],(-26),(-214227),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-3969),(-2835),(-1701),(-567),567,1701,2835,3969]),(-35),1993,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-4340),(-3100),(-1860),(-620),620,1860,3100,4340]),(-35),1940,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-3969),(-2835),(-1701),(-567),567,1701,2835,3969]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-4340),(-3100),(-1860),(-620),620,1860,3100,4340]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-77),(-153600),(-98304),(-25852),(-24576),10784,0,6144],#[0,(-717334),(-227282),(-619030),(-376080),(-150507),(-563734),(-557590)]],(-26),(-557590),2^60⟩,⟨EasternCensus.owner65,true,#[#[268341,114595,169891,212899,243619,262051,280483,286627],#[(-221184),(-153600),199003,(-55296),129630,(-6144),0,18432]],(-26),286627,2^60⟩),(⟨EasternCensus.owner67,false,#[#[10736,2544,0,(-8192),(-7475),717,7808,16000],#[(-525253),(-517061),(-509969),(-501777),(-429432),(-509253),(-511797),(-519989)]],(-14),(-509253),2^60⟩,⟨EasternCensus.owner67,true,#[#[101426,93234,92089,83897,84104,92296,99508,111112],#[(-15404),69307,0,8192,8399,207,(-938),(-9130)]],(-14),92296,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-125236),(-127096),(-118904),(-80023),(-69752),(-61560),(-36984),(-28792)],#[(-94088),(-69512),(-61320),(-36744),(-12168),(-3976),20600,28792],#[(-81920),(-57344),(-49152),36215,0,8192,32768,40960]],(-28),(-81920),2^60⟩,⟨EasternCensus.owner68,true,#[#[188546,163970,139394,111396,83769,55475,24427,0],#[188546,163970,132921,108345,83769,49003,24427,0],#[104776,80200,49152,24576,0,(-34767),(-59343),(-83919)]],(-14),270316,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-569469),(-555330),(-565963),(-564116),(-563696),(-563801),(-562048),(-560295)],#[628589,569469,571223,572976,574729,575243,575138,648271],#[(-5376),(-23535),(-21782),(-1975),0,(-18275),(-17867),11776]],(-21),(-8512),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-3476),(-2131),(-272),1693,2207,2207,13512,6030],#[50746,(-8162),(-6303),(-4444),(-2479),(-2479),(-1965),0],#[(-3824),(-3824),(-1859),0,1975,1859,2479,16778]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-12288),12288,24576,36864,36864,24576,0,(-36864)],#[(-923607),(-911319),(-886743),(-874455),(-874455),(-886743),(-911319),(-942753)]],(-7),(-885207),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-61440),(-24576),0,12288,49866,0,(-12288),(-33799)],#[(-61440),(-24576),0,187955,12288,0,(-21511),(-33799)]],(-21),(-19975),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-520453),(-516400),(-518017),(-517556),(-516732),(-514296),(-514296),(-511925)],#[549635,515606,516067,518042,530287,520413,522849,523673],#[(-10725),(-8282),(-5918),(-5918),(-3943),(-3119),0,6427]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[5230,5797,4583,5150,6394,8936,8936,11478],#[18925,(-5230),(-4663),(-2542),0,0,2542,41732],#[426100,428642,430763,431330,433305,434549,435116,446701]],(-21),439644,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-62933),(-19882),4694,4694,4694,(-19882),(-44458),(-47482)],#[(-718134),(-668982),(-644406),(-644406),(-551980),(-672006),(-696582),(-696582)]],(-19),(-688816),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-56610),(-49152),0,24576,24576,16961,(-7615),(-26463)],#[(-27566),(-30304),18848,43424,127771,24576,0,(-7615)]],(-21),20033,2^60⟩),(⟨EasternCensus.owner75,false,#[#[363552,356713,366953,361158,362314,389238,365978,376218],#[(-12666),(-2426),(-9002),1238,2394,(-3401),6839,0]],(-14),363552,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-14131),(-13467),(-6179),(-16419),(-16613),12914,(-10240),0],#[(-67870),(-57630),(-61496),(-51256),(-51450),(-61690),(-54402),(-53739)]],(-14),(-67870),2^60⟩)),((⟨EasternCensus.owner76,false,#[#[1084945,804695,782167,785898,786318,784270,806798,1105547],#[56882,(-22528),0,(-2048),(-1627),4346,(-20424),77484]],(-14),784270,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-2048),20480,(-2048),0,315,(-1627),26062,(-1627)],#[0,(-22528),0,(-1942),(-897),421,(-22107),79965]],(-14),(-1627),2^60⟩),(⟨EasternCensus.owner77,false,#[#[550149,505848,500001,514786,514754,499162,519642,557409],#[(-40960),(-20480),0,(-3892),(-15624),(-838),(-6686),(-27166)]],(-14),499162,2^60⟩,⟨EasternCensus.owner77,true,#[#[12858,(-365),(-20845),(-41325),(-20845),(-20860),0,25343],#[(-21990),(-1130),19350,19335,39815,19335,(-1145),0]],(-14),(-1510),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[321339,309051,321233,308945,309508,346672,331934,334005],#[(-91764),(-89694),(-79555),(-65813),(-66704),(-78992),(-66810),(-79098)]],(-14),242240,2^60⟩,⟨EasternCensus.owner78,true,#[#[12482,194,12482,194,0,29550,14918,27206],#[(-27012),(-14724),(-12094),2242,0,(-12288),0,(-12288)]],(-14),194,2^60⟩),(⟨EasternCensus.owner79,false,#[#[18432,0,(-18432),(-36864),(-55296),(-36864),2039,20471],#[(-57335),(-18432),0,18432,0,(-18432),(-36864),(-55296)]],(-14),(-36864),2^60⟩,⟨EasternCensus.owner79,true,#[#[137524,119092,116561,98129,96299,114731,133163,172228],#[(-32503),(-14071),4361,22793,20963,2531,0,(-18432)]],(-14),119092,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[(-26085),(-2104),(-30776),(-49991),(-49570),(-27042),0,(-5682)],#[3578,(-2104),24938,47466,47887,29284,0,23981]],(-14),(-2104),2^60⟩,⟨EasternCensus.owner81,true,#[#[(-28765),(-3139),(-31811),(-50920),(-49676),(-21004),0,(-5365)],#[473856,468491,489495,518167,519411,500302,471630,497256]],(-14),468491,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-1509),(-2104),(-31141),(-61861),(-61440),(-30720),0,18894],#[412138,431032,461752,492472,492893,462173,433136,432541]],(-14),431032,2^60⟩,⟨EasternCensus.owner82,true,#[#[941583,764186,733466,704535,705779,736605,767325,786536],#[(-22350),(-3139),27687,58407,59651,30720,0,1050]],(-14),764186,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[(-9552),701,(-15683),0,(-16384),(-32768),(-49152),(-38899)],#[22515,32768,16384,0,(-16384),(-701),(-17085),(-6832)]],(-14),(-16384),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-16856),(-472),(-8428),50777,(-24812),(-8428),(-16384),0],#[(-16856),(-472),(-8428),50777,47726,(-8428),(-16384),0]],(-14),(-16856),2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank20:Tariff:=.one ⟨#[39,59],0,(-12)⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140606,254735,158706,482328,185897,597565,400334,929678,166870,3118080,157655,937048,929680,929680,(-406260),929679,(-323938),929679,929678,929677,929679,4887552,929680,929677,929683,907963,147600,6974464,929679,1408617,465006,929679,578469,6773760,32768,929679,447598,4849664,32768,5152768,32768,929681,929685,309274,32768,7275520,185897,929680,426901,929681,32768,929682,525698,4963328,929677,929679,32768,8881152,32768,929679,929697,1369067],#[0,0,1931872,1537668,1539958,1937703,2852589,0,0,1537103,886864,598096,599340,891527,1552755,2898264,1923849,886758,356122,131072,131072,358601,894637,1985917,1537243,597990,131072,0,0,131072,601129,1560647,1539533,598411,131072,0,0,131492,601550,1562345,1931072,891104,358283,131072,131386,362322,898986,0,0,1552586,894109,600200,601444,898777,1573510,2886231,0,0,1948322,1558271,1559319,1954154,2895893,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9006777042275925628
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,316⟩,⟨1,1,316⟩),(4,⟨1,1,(-594)⟩,⟨1,1,1244⟩),(5,⟨1,1,1728⟩,⟨1,1,1560⟩),(7,⟨1,1,420⟩,⟨1,1,730⟩),(8,⟨1,1,(-10418)⟩,⟨1,1,28672⟩),(9,⟨1,1,2374⟩,⟨1,1,0⟩),(11,⟨1,1,1134⟩,⟨1,1,1240⟩),(13,⟨1,1,1134⟩,⟨1,1,1240⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m45,m45,m45,m45,m45,m45,m45,m45,m45,m45,m45,m2,m45,m45,m45,m45,m45,m45,m45,m45,m45,m45,m45,m4,m45,m45,m45,m45,m45,m5,m45,m45,m45,m45,m45,m7,m45,m45,m45,m46,m45,m9,m45,m45,m45,m45,m45,m10,m45,m45,m45,m45,m45,m45,m45,m11,m45,m45,m45,m12,m45,m45,m45,m45]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 316 #[0,(-1106),(-2212),(-3318),(-4424),(-5530),(-6636),(-7742),(-8848),(-9954),(-11060),(-12166),(-13272),(-14378),(-15484)]) (.straight 1 316 #[0,(-1106),(-2212),(-3318),(-4424),(-5530),(-6636),(-7742),(-8848),(-9954),(-11060),(-12166),(-13272),(-14378),(-15484)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-594) #[0,2079,4158,6237,8316,10395,12474,14553,16632,18711]) (.straight 1 1244 #[0,(-4354),(-8708),(-13062),(-17416),(-21770),(-26124),(-30478),(-34832),(-39186)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1728 #[0,(-6048),(-12096),(-18144),(-24192),(-30240),(-36288),(-42336),(-48384),(-54432)]) (.straight 1 1560 #[0,(-5460),(-10920),(-16380),(-21840),(-27300),(-32760),(-38220),(-43680),(-49140)]) rfl rfl rfl EasternCensus.covers25,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-342219),(-345018),(-341909),(-338508),(-336460),(-338508),(-339350),(-332270),(-326126),(-324078),(-326126),(-326968),(-319616),(-320458),(-313106)]) (.tiny #[(-18371),(-17536),(-16954),(-16119),(-12904),(-12069),(-11234),(-9186),(-9817),(-7769),(-5767),(-4931),(-2883),(-2048),0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 420 #[0,(-1470),(-2940),(-4410),(-5880),(-7350),(-8820),(-10290)]) (.straight 1 730 #[0,(-2555),(-5110),(-7665),(-10220),(-12775),(-15330),(-17885)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-10418) #[0,36463,72926,109389,145852]) (.straight 1 28672 #[0,(-100352),(-200704),(-301056),(-401408)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 2374 #[0,(-8309),(-16618),(-24927),(-33236),(-41545),(-49854)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,(-4096),(-16384),(-20480),(-16384),(-13508),(-13540),(-9444),(-13540),(-9444),(-6568),(-6599),(-2503),(-6599),(-2503)]) (.tiny #[(-25260),(-21454),(-20724),(-21454),(-20724),(-16628),(-15898),(-12775),(-8679),(-7949),(-8679),(-7949),0,4096,0]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1134 #[0,(-3969),(-7938),(-11907),(-15876),(-19845)]) (.straight 1 1240 #[0,(-4340),(-8680),(-13020),(-17360),(-21700)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1134 #[0,(-3969),(-7938),(-11907),(-15876)]) (.straight 1 1240 #[0,(-4340),(-8680),(-13020),(-17360)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-219324),(-221184),(-212992),(-188416),(-180224),(-155648),(-131072),(-122880),(-98304),(-90112),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[377092,352516,321467,296891,272315,237549,212973,188396,157348,132772,104478,73430,48854,24427,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[59120,0,1754,3506,5260,5773,5668,7421,9174,10928,11442,11337,13090,14843,87976]) (.tiny #[47270,(-11638),(-10293),(-8434),(-6575),(-5955),(-5955),(-4096),(-2237),(-273),(-272),242,2207,4065,6030]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[29182,(-4847),(-4386),(-2411),(-1950),(-1489),(-665),1310,1771,3681,6117,6117,8488,9377,11748]) (.tiny #[24155,0,567,(-647),(-80),487,1731,3706,4273,6394,8936,8936,11478,14020,53210]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137566+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart839632b1cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcca91bbdbd
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-2156),(-1540),(-924),(-308),308,924,1540,2156]),(-95),(-720),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[(-70),(-50),(-30),(-10),10,30,50,70]),(-105),572,2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[2492,1780,1068,356,(-356),(-1068),(-1780),(-2492)]),(-76),(-2136),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-1456),(-1040),(-624),(-208),208,624,1040,1456]),(-82),2496,2^60⟩)),((⟨EasternCensus.owner23,false,(Array.replicate 10 #[(-6832),(-4880),(-2928),(-976),976,2928,4880,6832]),(-70),0,2^60⟩,⟨EasternCensus.owner23,true,(Array.replicate 10 #[(-1211),(-865),(-519),(-173),173,519,865,1211]),(-70),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[400127,406396,408319,410367,411835,407567,407567,411836],#[(-400127),(-393858),(-391935),(-363216),(-360906),(-391934),(-388419),(-388418)],#[(-7440),(-3517),2627,4675,4096,2048,0,2048]],(-18),10240,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-2209),(-2055),0,148,239,1098,1253,2532],#[2209,3489,3643,4503,4657,4748,6796,6951],#[(-999006),(-997727),(-996804),(-995524),(-994419),(-992371),(-994419),(-994265)]],(-28),(-989524),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-462),(-330),(-198),(-66),66,198,330,462]),(-61),2262,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[(-924),(-660),(-396),(-132),132,396,660,924]),(-61),2988,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-13552),(-9680),(-5808),(-1936),1936,5808,9680,13552]),(-44),17424,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[(-5047),(-3605),(-2163),(-721),721,2163,3605,5047]),(-40),3605,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-819),(-585),(-351),(-117),117,351,585,819]),(-35),600,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-1281),(-915),(-549),(-183),183,549,915,1281]),(-49),2634,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[(-462),(-330),(-198),(-66),66,198,330,462]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[(-924),(-660),(-396),(-132),132,396,660,924]),(-28),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-819),(-585),(-351),(-117),117,351,585,819]),(-35),2443,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1281),(-915),(-549),(-183),183,549,915,1281]),(-35),2377,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-819),(-585),(-351),(-117),117,351,585,819]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1281),(-915),(-549),(-183),183,549,915,1281]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[0,(-161500),(-106204),(-63196),(-32476),39402,(-7900),14835],#[425842,(-290027),(-234731),127245,(-161003),(-96845),(-119837),(-113693)]],(-26),(-121593),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-226745),0,(-103865),(-60857),(-30137),(-11705),(-5561),12871],#[0,(-170104),(-546693),(-503685),(-472965),(-454533),(-436101),(-429957)]],(-26),(-435518),2^60⟩),(⟨EasternCensus.owner67,false,#[#[8021,(-1550),(-1968),(-10160),(-9568),(-8192),0,6134],#[(-562290),(-556156),(-547964),(-477688),(-477330),(-554187),(-554605),(-562797)]],(-14),(-556156),2^60⟩,⟨EasternCensus.owner67,true,#[#[6323,0,(-408),(-8600),(-8682),(-490),1524,9716],#[(-10206),(-2014),0,8192,76354,(-82),(-490),(-6813)]],(-14),(-490),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-23061),0,8192,31253,54315,62507,85568,93760],#[0,23061,31253,54315,77376,85568,108629,116821],#[(-108629),(-49387),(-77376),(-54315),(-31253),(-23061),0,8192]],(-28),101951,2^60⟩,⟨EasternCensus.owner68,true,#[#[218658,208975,185196,175513,156513,132734,123052,99273],#[20112,10429,(-13350),0,(-42033),(-65812),(-75494),(-99273)],#[61347,51664,27886,19694,0,(-24576),(-34259),(-58037)]],(-14),179240,2^60⟩),(⟨EasternCensus.owner70,false,#[#[614033,614033,614741,615449,615581,615581,616997,616997],#[583828,528980,529688,530396,530528,530528,531944,531944],#[456723,442198,441659,442367,444911,443075,443207,468500]],(-21),1591732,2^60⟩,⟨EasternCensus.owner70,true,#[#[115246,115490,115957,116629,116650,116762,117789,118033],#[56582,(-2543),(-2299),(-1272),(-661),(-1139),867,0],#[15915,(-1292),(-1271),0,0,112,561,21732]],(-21),118315,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-16676),0,24576,36864,36864,24576,0,(-36864)],#[20188,44764,61440,73728,73728,61440,36864,0]],(-7),58588,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-61440),(-24576),0,50826,12288,0,(-12288),(-36864)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-49152)]],(-21),(-35328),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-4266),(-4266),(-3408),(-1715),(-857),0,0,1693],#[0,857,1715,3408,4266,4266,5123,6817],#[379923,380780,382474,383331,384800,384189,385882,391374]],(-21),388796,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-5198),(-3181),(-4192),(-4039),(-3623),(-3032),(-2653),(-2463)],#[(-2145),(-1955),(-1576),10647,11063,(-416),0,590],#[(-774),(-569),(-154),0,590,1006,1385,3968]],(-21),(-1),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[(-569737),(-520585),(-487817),(-435044),(-471433),(-487817),(-520585),(-547929)],#[(-54576),(-5424),27344,203054,43728,106689,0,(-32768)]],(-21),(-502153),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-32768),16384,49152,65536,117542,49152,32768,0],#[(-1083578),(-1034426),(-1001658),(-985274),(-821493),(-1001658),(-1034426),(-1050810)]],(-21),(-983226),2^60⟩),(⟨EasternCensus.owner74,false,#[#[13727,51226,73728,73728,73728,49152,0,24576],#[(-24576),24576,49152,130987,73728,49152,0,0]],(-19),76800,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-159884),(-130822),(-118584),(-94008),(-94008),(-104312),(-128888),(-153464)],#[(-758746),(-758383),(-709231),(-607669),(-608035),(-709231),(-733807),(-744111)]],(-21),(-835047),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[4759,(-5481),0,(-10240),(-7314),2926,8969,19209],#[(-118595),(-108355),(-102313),(-92073),(-89146),(-99386),(-93906),(-104146)]],(-14),(-99387),2^60⟩,⟨EasternCensus.owner75,true,#[#[18740,8500,10240,0,(-81),10159,11899,22139],#[(-13639),(-3399),(-1659),8671,8500,(-1740),0,(-10240)]],(-14),8500,2^60⟩),(⟨EasternCensus.owner76,false,#[#[355059,82165,53737,57763,57896,53758,82186,53758],#[0,(-76286),(-53294),(-57896),(-57763),(-50743),(-76265),(-104693)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[990015,706687,684159,688298,688714,684687,713115,994900],#[(-50956),(-22528),0,(-4026),(-3610),1160,(-22000),(-44528)]],(-14),684687,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[487161,466681,476217,455737,456946,471458,461173,481653],#[(-20480),0,(-10284),4227,21861,(-15044),(-5508),(-25988)]],(-14),461173,2^60⟩,⟨EasternCensus.owner77,true,#[#[5561,(-14919),(-4545),0,264,(-4112),(-13233),33489],#[(-22166),(-1686),(-10806),20175,(-14919),(-10374),0,(-20480)]],(-14),(-14919),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-14449),(-26737),(-14474),(-26762),(-23836),(-11548),(-12288),0],#[0,12288,11548,23836,26762,14474,26737,14449]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[306862,298524,303097,290809,290728,303016,297973,310261],#[(-157196),(-144908),(-149950),(-135524),(-137743),(-150031),(-145459),(-153797)]],(-14),153065,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[31025,415,0,(-18432),(-14538),(-1057),18151,41162],#[(-55015),(-35807),(-17375),(-3894),0,(-18432),(-18847),(-37279)]],(-14),(-18432),2^60⟩,⟨EasternCensus.owner79,true,#[#[49828,31396,12964,0,(-48504),6792,25224,53083],#[0,18432,73728,215517,73728,30693,12261,(-6171)]],(-14),43656,2^60⟩),(⟨EasternCensus.owner81,false,#[#[721205,739701,711029,690479,690611,711049,739721,954824],#[438026,435468,464604,484578,484710,464161,435489,453984]],(-14),1175189,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-11448),0,(-28672),(-49110),(-48694),(-28144),528,(-6563)],#[0,(-7091),21581,42131,42547,22741,(-6563),4885]],(-14),(-6563),2^60⟩)))
def axisTuples6:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[6081,0,(-21628),(-58998),(-58866),(-30699),21,190548],#[352473,374492,405212,433378,433510,407763,374512,368432]],(-14),374512,2^60⟩,⟨EasternCensus.owner82,true,#[#[17485,(-528),(-28694),(-59414),(-58998),(-28278),0,183480],#[0,17485,45763,76483,76899,46179,18013,0]],(-14),17485,2^60⟩),(⟨EasternCensus.owner83,false,#[#[95071,78687,62303,45919,16384,0,(-16384),(-32768)],#[0,(-16384),(-32768),(-49152),(-18479),(-95071),(-111455),(-127839)]],(-14),(-32768),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-606443),(-590059),(-573675),(-524523),(-483738),(-524523),(-508139),(-491755)],#[(-16384),0,16384,0,49152,65536,81920,98304]],(-14),(-508139),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,141202,252089,158731,887860,184135,505720,393289,604902,165399,3118080,156183,658224,833153,1194652,887860,887859,179899,887859,887861,590662,887860,4887552,887861,887860,845161,887861,887860,6974464,164479,887860,462921,887861,579302,6773760,32768,412700,445513,887859,32768,5152768,32768,887860,887864,250078,32768,7275520,184135,1116598,887860,887860,32768,887862,527796,4963328,887859,887860,32768,8881152,32768,887860,887860,1315456],#[0,0,1932291,1537899,1538509,1934555,2860619,0,0,1538763,892199,601451,601867,893357,1542119,2901099,1934075,892663,359015,131072,131072,360111,896070,1951809,1542321,601339,131072,0,0,131072,601867,1547203,1544405,601471,131072,0,0,131203,601999,1550363,1935568,895213,359774,131072,131092,360813,897166,0,0,1560746,896449,601472,601888,897607,1556506,2895819,0,2874534,1943393,1553986,1554271,1945658,2919135,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank24,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank28,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),bank30,(Tariff.axes axisTuples6.1.1 axisTuples6.1.2),(Tariff.axes axisTuples6.2.1 axisTuples6.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[4,5,8,10,20],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18266600088614731775,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351781500
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,616⟩,⟨1,1,20⟩),(4,⟨1,1,(-712)⟩,⟨1,1,416⟩),(5,⟨1,1,1952⟩,⟨1,1,346⟩),(7,⟨1,1,132⟩,⟨1,1,264⟩),(8,⟨1,1,3872⟩,⟨1,1,1442⟩),(9,⟨1,1,234⟩,⟨1,1,366⟩),(10,⟨1,1,132⟩,⟨1,1,264⟩),(11,⟨1,1,234⟩,⟨1,1,366⟩),(13,⟨1,1,234⟩,⟨1,1,366⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠55 ∧ s≠57) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠55 ∧ s≠57 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m47,m47,m47,m47,m47,m47,m47,m47,m47,m47,m47,m2,m47,m47,m47,m47,m47,m47,m47,m47,m47,m47,m47,m4,m47,m47,m47,m47,m47,m5,m47,m47,m47,m47,m47,m7,m47,m47,m47,m48,m47,m9,m47,m47,m47,m47,m47,m10,m47,m47,m47,m47,m47,m47,m47,m11,m47,m47,m47,m12,m47,m47,m47,m47]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 616 #[0,(-2156),(-4312),(-6468),(-8624),(-10780),(-12936),(-15092),(-17248),(-19404),(-21560),(-23716),(-25872),(-28028),(-30184)]) (.straight 1 20 #[0,(-70),(-140),(-210),(-280),(-350),(-420),(-490),(-560),(-630),(-700),(-770),(-840),(-910),(-980)]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-712) #[0,2492,4984,7476,9968,12460,14952,17444,19936,22428,24920]) (.straight 1 416 #[0,(-1456),(-2912),(-4368),(-5824),(-7280),(-8736),(-10192),(-11648),(-13104),(-14560)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1952 #[0,(-6832),(-13664),(-20496),(-27328),(-34160),(-40992),(-47824),(-54656),(-61488),(-68320)]) (.straight 1 346 #[0,(-1211),(-2422),(-3633),(-4844),(-6055),(-7266),(-8477),(-9688),(-10899),(-12110)]) rfl rfl rfl EasternCensus.covers23,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[0,6269,8192,10240,11708,7440,7440,11709,15632,19901,15633,15633,19148,19149,23418]) (.tiny #[0,154,1434,1588,2448,2539,2693,4741,4896,4987,5846,6001,7280,8204,9483]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 132 #[0,(-462),(-924),(-1386),(-1848),(-2310),(-2772),(-3234)]) (.straight 1 264 #[0,(-924),(-1848),(-2772),(-3696),(-4620),(-5544),(-6468)]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 3872 #[0,(-13552),(-27104),(-40656),(-54208),(-67760)]) (.straight 1 1442 #[0,(-5047),(-10094),(-15141),(-20188),(-25235)]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 234 #[0,(-819),(-1638),(-2457),(-3276),(-4095),(-4914)]) (.straight 1 366 #[0,(-1281),(-2562),(-3843),(-5124),(-6405),(-7686)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 132 #[0,(-462),(-924),(-1386),(-1848)]) (.straight 1 264 #[0,(-924),(-1848),(-2772),(-3696)]) rfl rfl rfl EasternCensus.covers57,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 234 #[0,(-819),(-1638),(-2457),(-3276),(-4095)]) (.straight 1 366 #[0,(-1281),(-2562),(-3843),(-5124),(-6405)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 234 #[0,(-819),(-1638),(-2457),(-3276)]) (.straight 1 366 #[0,(-1281),(-2562),(-3843),(-5124)]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-23061),0,8192,31253,39445,62506,85568,93760,116821,125013,148074,171136,179328,202389,210581]) (.tiny #[238770,229087,205308,195625,171846,152846,143163,119384,109701,85923,66922,57240,33461,23779,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[1197861,1143013,1143013,1143721,1144429,1144561,1144561,1145269,1145977,1146109,1146109,1147525,1147525,1148941,1148941]) (.tiny #[171828,112703,112947,113191,113658,114107,114219,114463,115490,115511,115623,116650,116762,117789,118033]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[(-4266),(-4266),(-3409),(-2551),(-1693),0,0,857,1715,3408,4266,4266,5123,6816,8510]) (.tiny #[(-7343),(-7153),(-6774),(-6184),(-5994),(-5615),(-5199),(-4608),(-4455),(-4039),(-3623),(-3069),(-2879),(-2463),(-1873)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples6.1.1 axisTuples6.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.2.1 axisTuples6.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartcca91bbdbd
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8a9f489e50
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart8a9f489e50.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart8a9f489e50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart8a9f489e50
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h35:q 34=32) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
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
end OriginalBoard8.Tariffs.ActualChart8a9f489e50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart67f672600e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart67f672600e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart67f672600e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart67f672600e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h35:q 34=4) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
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
end OriginalBoard8.Tariffs.ActualChart67f672600e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart18c4402808
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart18c4402808.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart18c4402808
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart18c4402808
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h35:q 34=3) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart18c4402808
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2197481b38
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart2197481b38.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart2197481b38
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2197481b38
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h7:q 6=18) (h5:q 4=21) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({4,6,7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h5
  · subst i; exact h7
  · subst i; exact h8
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart2197481b38
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte25c1bb593
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharte25c1bb593.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharte25c1bb593
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte25c1bb593
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h7:q 6=18) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (omit5:q 4≠21) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({6,7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h7
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit5)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharte25c1bb593
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4c46292a50
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart4c46292a50.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4c46292a50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4c46292a50
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h7:q 6=38) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({6,7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h7
  · subst i; exact h8
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart4c46292a50
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd509bfcc0
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartdd509bfcc0.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartdd509bfcc0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartdd509bfcc0
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h7:q 6=51) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({6,7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h7
  · subst i; exact h8
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartdd509bfcc0
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1d77963c6d
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart1d77963c6d.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart1d77963c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart1d77963c6d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (h7:q 6=52) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({6,7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h7
  · subst i; exact h8
  · subst i; exact h12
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
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart1d77963c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbf5d43714c
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartbf5d43714c.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartbf5d43714c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbf5d43714c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=31) (omit35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (omit7:q 6≠18 ∧ q 6≠38 ∧ q 6≠51 ∧ q 6≠52) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit7)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartbf5d43714c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart05efeaad9a
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart05efeaad9a.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart05efeaad9a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart05efeaad9a
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (h8:q 7=39) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h20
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
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart05efeaad9a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte3fc18e21f
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharte3fc18e21f.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharte3fc18e21f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte3fc18e21f
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h20:q 19=61) (omit8:q 7≠31 ∧ q 7≠39) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,19,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit8)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharte3fc18e21f
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc91f76fe61
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartc91f76fe61.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137607+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartc91f76fe61
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc91f76fe61
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h50:q 49=16) (h8:q 7=39) (omit20:q 19≠61) : original q≤550428:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,23,29,35,39,41,47,49,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h50
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137607 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartc91f76fe61
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart62375109c7
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart62375109c7.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart62375109c7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart62375109c7
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (h50:q 49=16) (omit20:q 19≠61) (omit8:q 7≠39) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,49,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h50
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit8)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart62375109c7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fe0c9b732
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart0fe0c9b732.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137608+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart0fe0c9b732
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fe0c9b732
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=55) (omit20:q 19≠61) (omit50:q 49≠16) : original q≤550432:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit50)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137608 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart0fe0c9b732
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart839632b1cc
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137566+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart839632b1cc.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137566+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart839632b1cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart839632b1cc
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (h40:q 39=57) : original q≤550264:=by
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
 exact actualBothBound chart freeChairs actualChairs 137566 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart839632b1cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcca91bbdbd
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartcca91bbdbd.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartcca91bbdbd
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcca91bbdbd
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=1) (omit40:q 39≠55 ∧ q 39≠57) : original q≤550460:=by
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
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartcca91bbdbd
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch0aaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p35:q 34=32):original q≤550468:=by
 exact le_trans (ActualChart8a9f489e50.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0aaaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p35:q 34=4):original q≤550468:=by
 exact le_trans (ActualChart67f672600e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0aaabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p35:q 34=3):original q≤550468:=by
 exact le_trans (ActualChart18c4402808.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0aaabbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=18) (p5:q 4=21) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 exact le_trans (ActualChart2197481b38.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch0aaabbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=18) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (o5:q 4≠21):original q≤550468:=by
 exact le_trans (ActualCharte25c1bb593.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)) (by decide)
private theorem pricedBranch0aaabbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=18) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 4=21
 · exact pricedBranch0aaabbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch0aaabbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch0aaabbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=38) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 exact le_trans (ActualChart4c46292a50.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch0aaabbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=51) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 exact le_trans (ActualChartdd509bfcc0.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch0aaabbbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (p7:q 6=52) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 exact le_trans (ActualChart1d77963c6d.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch0aaabbbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (o7:q 6≠18 ∧ q 6≠38 ∧ q 6≠51 ∧ q 6≠52):original q≤550468:=by
 exact le_trans (ActualChartbf5d43714c.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)) (by decide)
private theorem pricedBranch0aaabbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (o7:q 6≠18 ∧ q 6≠38 ∧ q 6≠51):original q≤550468:=by
 by_cases e:q 6=52
 · exact pricedBranch0aaabbbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch0aaabbbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch0aaabbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (o7:q 6≠18 ∧ q 6≠38):original q≤550468:=by
 by_cases e:q 6=51
 · exact pricedBranch0aaabbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch0aaabbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch0aaabbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32) (o7:q 6≠18):original q≤550468:=by
 by_cases e:q 6=38
 · exact pricedBranch0aaabbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch0aaabbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch0aaabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠3 ∧ q 34≠4 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 6=18
 · exact pricedBranch0aaabbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch0aaabbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch0aaabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠4 ∧ q 34≠32):original q≤550468:=by
 by_cases e:q 34=3
 · exact pricedBranch0aaabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0aaabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch0aaab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31) (o35:q 34≠32):original q≤550468:=by
 by_cases e:q 34=4
 · exact pricedBranch0aaaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0aaabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch0aaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=31):original q≤550468:=by
 by_cases e:q 34=32
 · exact pricedBranch0aaaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0aaab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch0aaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (p8:q 7=39):original q≤550468:=by
 exact le_trans (ActualChart05efeaad9a.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0aabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (o8:q 7≠31 ∧ q 7≠39):original q≤550468:=by
 exact le_trans (ActualCharte3fc18e21f.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch0aab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61) (o8:q 7≠31):original q≤550468:=by
 by_cases e:q 7=39
 · exact pricedBranch0aaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0aabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch0aa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p20:q 19=61):original q≤550468:=by
 by_cases e:q 7=31
 · exact pricedBranch0aaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0aab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch0abaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p50:q 49=16) (p8:q 7=39) (o20:q 19≠61):original q≤550468:=by
 exact le_trans (ActualChartc91f76fe61.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0abab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p50:q 49=16) (o20:q 19≠61) (o8:q 7≠39):original q≤550468:=by
 exact le_trans (ActualChart62375109c7.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0aba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (p50:q 49=16) (o20:q 19≠61):original q≤550468:=by
 by_cases e:q 7=39
 · exact pricedBranch0abaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0abab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch0abb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (o20:q 19≠61) (o50:q 49≠16):original q≤550468:=by
 exact le_trans (ActualChart0fe0c9b732.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch0ab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55) (o20:q 19≠61):original q≤550468:=by
 by_cases e:q 49=16
 · exact pricedBranch0aba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch0abb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch0a(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=55):original q≤550468:=by
 by_cases e:q 19=61
 · exact pricedBranch0aa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch0ab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
private theorem pricedBranch0ba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (p40:q 39=57):original q≤550468:=by
 exact le_trans (ActualChart839632b1cc.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)) (by decide)
private theorem pricedBranch0bb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (o40:q 39≠55 ∧ q 39≠57):original q≤550468:=by
 exact le_trans (ActualChartcca91bbdbd.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind)) (by decide)
private theorem pricedBranch0b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1) (o40:q 39≠55):original q≤550468:=by
 by_cases e:q 39=57
 · exact pricedBranch0ba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch0bb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind)
private theorem pricedBranch0(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=1):original q≤550468:=by
 by_cases e:q 39=55
 · exact pricedBranch0a q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch0b q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
theorem upperWithPrinted56AtOneInTheOriginal42At8Room(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8)(p56:q 55=1):original q≤550468:=pricedBranch0 q p60 p30 p48 p36 p24 p12 p42 p56
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.upperWithPrinted56AtOneInTheOriginal42At8Room
