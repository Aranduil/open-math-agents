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
namespace OriginalBoard8.Tariffs.ActualChart92e50b53a8
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,1,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner7,false,(Array.replicate 12 #[(-420),(-300),(-180),(-60),60,180,300,420]),(-83),392,2^60⟩,⟨EasternCensus.owner7,true,(Array.replicate 12 #[0,0,0,0,0,0,0,0]),(-89),512,2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-76),(-6144),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-7728),(-5520),(-3312),(-1104),1104,3312,5520,7728]),(-72),2048,2^60⟩)),((⟨EasternCensus.owner24,false,(Array.replicate 9 #[(-1092),(-780),(-468),(-156),156,468,780,1092]),(-70),1092,2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[238,170,102,34,(-34),(-102),(-170),(-238)]),(-68),(-170),2^60⟩),(⟨EasternCensus.owner35,false,#[#[14336,24576,30720,32768,30720,31535,14336,0],#[(-368144),(-357904),(-351760),(-349712),(-65831),(-47029),0,(-382480)]],(-6),(-335376),2^60⟩,⟨EasternCensus.owner35,true,#[#[1931,(-117),1931,(-117),0,5716,0,(-2048)],#[70442,56822,54774,56822,56939,54891,145059,54891]],(-14),56822,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-847),(-605),(-363),(-121),121,363,605,847]),(-61),2867,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[189,135,81,27,(-27),(-81),(-135),(-189)]),(-51),1455,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-9275),(-6625),(-3975),(-1325),1325,3975,6625,9275]),(-44),11925,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[7987,5705,3423,1141,(-1141),(-3423),(-5705),(-7987)]),(-30),5705,2^60⟩)),((⟨EasternCensus.owner52,false,(Array.replicate 4 #[(-21588),(-15420),(-9252),(-3084),3084,9252,15420,21588]),(-23),(-16968),2^60⟩,⟨EasternCensus.owner52,true,(Array.replicate 4 #[(-7518),(-5370),(-3222),(-1074),1074,3222,5370,7518]),(-33),5832,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[14,10,6,2,(-2),(-6),(-10),(-14)]),(-28),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-35),2414,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[14,10,6,2,(-2),(-6),(-10),(-14)]),(-35),2558,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[14,10,6,2,(-2),(-6),(-10),(-14)]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[103062,(-55296),0,73850,73728,139292,98304,105605],#[(-432388),(-364804),(-309508),83607,0,(-217348),(-210047),(-203903)]],(-26),(-105599),2^60⟩,⟨EasternCensus.owner65,true,#[#[68401,74545,74545,123697,123697,142129,148273,154417],#[(-86016),(-79872),(-73728),(-55296),103933,115107,0,0]],(-16),74545,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-97489),(-78646),(-70454),(-51611),(-27035),(-18843),0,8192],#[0,18843,27035,100753,70454,78646,97489,105681],#[(-100753),(-81910),(-73718),0,15902,(-22107),(-3264),4928]],(-28),13120,2^60⟩,⟨EasternCensus.owner68,true,#[#[8192,0,(-21570),(-29762),(-10543),(-59525),(-67717),(-89287)],#[(-8192),(-16384),(-37954),(-46146),(-54338),(-75909),(-84101),(-105671)],#[(-363160),(-371352),(-392922),(-306178),(-355330),(-430877),(-439069),(-460639)]],(-14),(-460639),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[1570694,1304561,1305036,1305800,1305800,1305800,1318126,1307097],#[62623,0,475,1297,1417,1417,2061,66844],#[482247,460390,460409,461706,461706,461706,461995,485642]],(-21),1771602,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-551269),(-551342),(-551283),(-551210),(-551210),(-551283),(-551225),(-551167)],#[547202,547144,547202,547334,547260,547187,547260,610659],#[0,0,(-73),58,58,58,(-15),22310]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-3032),(-2615),(-2198),(-1644),(-1308),(-971),(-971),0],#[36381,(-1725),(-1308),(-336),0,0,336,891],#[(-1725),(-1389),0,0,0,336,2453,1670]],(-21),1911,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,(-15),(-15),(-15),(-15)],#[0,(-38818),(-38818),(-38745),(-38818),(-38833),(-38833),(-38833)],#[15,1306,15,0,0,0,0,(-15)]],(-21),(-34225),2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-39398),9754,42522,101904,103470,42522,26138,0],#[(-1059282),(-1053729),(-1020961),(-1004577),(-1004577),(-1020961),(-1047100),(-1063484)]],(-21),(-1002530),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-98304),(-49152),(-16384),52913,0,(-16384),(-32768),(-65536)],#[(-49152),0,32768,49152,239859,32768,0,(-16384)]],(-21),(-14336),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-27780),0,24576,24576,24576,0,18892,(-26081)],#[(-173841),(-124689),(-100113),3652,(-2758),0,(-150770),(-150770)]],(-19),(-123122),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-122880),(-49152),0,24576,24576,21574,(-3002),(-26876)],#[(-99006),11202,23874,135896,48450,24576,0,(-3002)]],(-21),24646,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[9083,(-1157),36283,0,311,36716,13475,11280],#[0,(-2195),729,10969,12846,2198,23366,2198]],(-14),11280,2^60⟩,⟨EasternCensus.owner75,true,#[#[330514,320274,343563,320274,320224,330464,320283,330036],#[(-9763),(-10),(-10191),49,0,(-10240),0,(-10240)]],(-14),320273,2^60⟩),(⟨EasternCensus.owner76,false,#[#[28662,6134,(-22071),(-29634),(-29514),(-21951),577,(-21951)],#[80536,(-577),31844,29514,29634,33151,0,(-28662)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[60537,88998,60537,53094,53094,60522,89185,60522],#[29,(-83050),(-51046),(-53094),(-53094),(-51061),(-83065),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[59128,38648,20480,0,242,20722,41202,93366],#[(-23034),(-2554),17926,38406,38648,18168,0,(-20480)]],(-14),38648,2^60⟩,⟨EasternCensus.owner77,true,#[#[71720,20022,(-11198),(-31678),(-20480),0,20480,71735],#[(-458),20022,40502,79240,72180,51700,31220,0]],(-14),40502,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-3964),(-16252),(-3964),(-15523),(-15212),25970,0,(-1767)],#[0,(-1767),1157,13445,15322,2198,14486,2198]],(-14),(-1767),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-12288),(-428),(-12716),(-12765),(-477),(-12765),(-477)],#[0,12288,0,12288,12239,(-49),11811,(-477)]],(-14),(-477),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[215041,11047,(-17625),(-40032),(-39911),(-12951),11625,4239],#[(-4239),(-11625),12951,39911,40032,17625,(-11047),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-9322),(-186),(-28858),(-51401),(-51401),(-22729),0,205744],#[9352,0,22729,51401,51401,28858,186,9322]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[78728,65200,34480,0,121,35111,65831,82967],#[(-52247),(-35111),92,30599,30720,0,(-34480),(-48008)]],(-14),30720,2^60⟩,⟨EasternCensus.owner82,true,#[#[80775,65335,34615,0,(-54),34801,65521,80746],#[(-80746),(-65521),(-30666),54,0,(-30720),(-65335),(-80775)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[16384,0,(-11345),(-27729),(-46329),(-62713),(-74058),(-90442)],#[60497,44113,32768,16384,0,(-18600),(-29945),(-46329)]],(-14),(-29945),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,16384,32768,111321,119513,81920,98304,114688],#[(-81920),(-65536),(-49152),(-65536),(-16384),0,16384,32768]],(-14),32768,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank15:Tariff:=.one ⟨#[29,44,59],(-7),(-5)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140349,256546,156091,514823,183763,502937,414528,605332,165184,3118080,155969,910164,809435,910166,910165,910172,182198,1366781,961380,910164,176432,4887552,472381,589725,770995,1181046,156721,6974464,288898,1403698,466386,910164,579929,6773760,32768,374643,448978,910175,32768,5152768,32768,998729,4319232,276523,32768,7275520,183763,1176099,910163,1036572,32768,4811776,528532,4963328,502934,449842,32768,8881152,32768,401633,1506131,910170],#[0,0,1935868,1542993,1542922,1942431,0,0,0,1544683,890414,601646,601646,890402,1543378,2865854,1929108,890832,359699,131072,131072,359684,890949,1945799,1545021,601781,131072,0,0,131072,601967,1544993,1545623,601902,131072,0,0,131072,602088,1545118,1931161,892139,360575,131191,131191,360560,892127,0,0,1549127,892475,602277,602224,892606,1564083,0,0,2880593,1934529,1547218,1547163,1945511,2879861,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank18,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank27,bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[4,5,8,10,20],#[],#[],#[],#[4,11,22],#[],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9114863433332817468
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,120⟩,⟨1,1,0⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,2208⟩),(5,⟨1,1,312⟩,⟨1,1,(-68)⟩),(7,⟨1,1,242⟩,⟨1,1,(-54)⟩),(8,⟨1,1,2650⟩,⟨1,1,(-2282)⟩),(9,⟨1,1,6168⟩,⟨1,1,2148⟩),(10,⟨1,1,292⟩,⟨1,1,(-4)⟩),(11,⟨1,1,292⟩,⟨1,1,(-4)⟩),(13,⟨1,1,292⟩,⟨1,1,(-4)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m49,m49,m49,m49,m49,m49,m49,m49,m49,m49,m49,m2,m49,m49,m49,m49,m49,m49,m49,m49,m49,m49,m49,m4,m49,m49,m49,m49,m49,m5,m49,m49,m49,m49,m49,m7,m49,m49,m49,m49,m49,m9,m49,m49,m11,m49,m49,m10,m49,m49,m49,m49,m49,m8,m49,m50,m49,m49,m49,m12,m49,m49,m49,m49]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 120 #[0,(-420),(-840),(-1260),(-1680),(-2100),(-2520),(-2940),(-3360),(-3780),(-4200),(-4620),(-5040)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers7,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512,71680]) (.straight 1 2208 #[0,(-7728),(-15456),(-23184),(-30912),(-38640),(-46368),(-54096),(-61824),(-69552),(-77280)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 312 #[0,(-1092),(-2184),(-3276),(-4368),(-5460),(-6552),(-7644),(-8736),(-9828)]) (.straight 1 (-68) #[0,238,476,714,952,1190,1428,1666,1904,2142]) rfl rfl rfl EasternCensus.covers24,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 242 #[0,(-847),(-1694),(-2541),(-3388),(-4235),(-5082),(-5929)]) (.straight 1 (-54) #[0,189,378,567,756,945,1134,1323]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 2650 #[0,(-9275),(-18550),(-27825),(-37100),(-46375)]) (.straight 1 (-2282) #[0,7987,15974,23961,31948,39935]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 6168 #[0,(-21588),(-43176),(-64764),(-86352)]) (.straight 1 2148 #[0,(-7518),(-15036),(-22554),(-30072)]) rfl rfl rfl EasternCensus.covers52,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088)]) (.straight 1 (-4) #[0,14,28,42,56]) rfl rfl rfl EasternCensus.covers57,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088),(-5110)]) (.straight 1 (-4) #[0,14,28,42,56,70]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 292 #[0,(-1022),(-2044),(-3066),(-4088)]) (.straight 1 (-4) #[0,14,28,42,56]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-97489),(-78646),(-70454),(-51611),(-43419),(-24576),0,8192,27035,35227,54070,78646,86838,105681,113873]) (.tiny #[0,(-8192),(-29762),(-37954),(-59524),(-67717),(-75909),(-97479),(-105671),(-127241),(-135434),(-143626),(-165196),(-173388),(-194958)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[1633317,1367184,1304561,1305036,1305511,1305800,1305800,1306275,1307097,1307217,1307217,1307861,1308514,1309158,1373941]) (.tiny #[(-4067),(-4140),(-4198),(-4140),(-4081),(-4082),(-4155),(-4096),(-4023),(-4023),(-4096),(-4038),(-3980),(-3907),59492]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[33349,(-4757),(-4340),(-3923),(-3506),(-3033),(-2696),(-2696),(-2279),(-1308),(-972),(-971),(-635),(-80),891]) (.tiny #[0,(-38818),(-38818),(-38818),(-38818),(-38833),(-38833),(-38833),(-38833),(-38848),(-38848),(-38848),(-38848),(-38848),(-38848)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart92e50b53a8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart72f48269eb
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,17,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,2,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,58,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner13,false,(Array.replicate 10 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-76),(-6144),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-8190),(-5850),(-3510),(-1170),1170,3510,5850,8190]),(-72),2048,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-44),9216,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[8190,5850,3510,1170,(-1170),(-3510),(-5850),(-8190)]),(-30),5850,2^60⟩)),((⟨EasternCensus.owner54,false,#[#[45056,(-8192),(-1317),0,0,(-10240),(-45397),46763],#[(-331435),(-366592),(-359717),(-311296),(-219136),(-92160),0,(-35157)],#[(-15262),(-22479),0,69388,(-25844),(-50420),(-74996),(-111860)]],(-9),(-388852),2^60⟩,⟨EasternCensus.owner54,true,#[#[(-12288),0,0,0,0,12288,12288,24576],#[(-24576),(-24576),(-12288),(-12288),235179,0,620544,878592],#[160573,0,0,0,12288,12288,24576,24576]],(-27),13824,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-1707),(-172032),18676,(-43008),(-43008),(-24576),(-18432),0],#[0,(-147456),(-92160),239616,155648,0,18432,24576]],(-26),6144,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-375320),(-451584),(-302080),(-382293),(-396288),(-365568),(-347136),(-340992)],#[0,(-79141),(-48421),(-29989),(-23845),6875,25307,31451]],(-16),(-420133),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-24576),0,(-60075),(-35499),(-26283),(-17067),7509,16725],#[(-110592),(-86016),(-76800),(-19456),(-43008),(-33792),(-9216),0],#[(-67584),(-43008),(-33792),(-9216),0,9216,33792,43008]],(-28),(-51883),2^60⟩,⟨EasternCensus.owner68,true,#[#[15019,16384,8192,0,1365,(-6827),(-15019),42667],#[0,(-8192),273408,(-15019),(-23211),(-31403),(-30037),(-38229)],#[(-1365),(-9557),(-1365),0,84309,(-32768),(-31403),(-39595)]],(-14),(-24576),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-2048),(-2048),(-4096),(-4096),(-4096),(-4096),8192,8192],#[57344,0,0,0,0,(-2048),(-2048),59051],#[18432,2048,2048,2048,2048,0,0,20139]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[57344,71680,59392,59392,59392,59392,61440,61440],#[0,(-59392),(-59392),(-57344),(-57344),(-57344),(-57344),0],#[16384,(-2048),(-2048),0,0,0,0,16384]],(-21),4096,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[34816,0,0,14336,0,0,0,36523],#[0,0,0,0,0,6144,0,1707]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[311808,311808,311808,311808,311808,311808,311808,311808],#[(-91136),(-111616),(-111616),(-111616),(-111616),(-111616),(-111616),(-91136)],#[(-204800),(-204800),(-204800),(-204800),(-204800),(-198656),(-204800),(-204800)]],(-21),0,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-97963),(-8143),(-16384),26380,0,(-16384),(-49152),(-81920)],#[(-1700864),(-1651712),(-1618944),(-1417216),(-1417216),(-1618944),(-1651712),(-1684480)]],(-21),(-1682432),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-69876),(-32768),261266,78409,16384,0,(-16384),(-49152)],#[(-16384),0,617472,49152,252587,32768,0,(-16384)]],(-21),2048,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-1707),24576,(-24576),(-24576),(-24576),0,0,0],#[(-98304),(-49152),(-24576),(-24576),(-24576),0,0,0]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-11947),(-9899),(-8192),16384,16384,0,(-9899),39253],#[(-1442914),(-1369186),(-1320034),(-1089634),(-1101922),(-1246306),(-1256204),(-1272588)]],(-21),(-1253133),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-1707),(-1707),(-1707),(-11947),(-11947),(-4486),5754,0],#[(-1707),(-7461),2779,10240,10240,0,0,0]],(-14),(-1707),2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,0,10240,0,0,10240,0,10240],#[0,10240,0,15165,10240,0,10240,0]],(-14),10240,2^60⟩)),((⟨EasternCensus.owner76,false,#[#[0,28672,0,6144,6144,0,28672,0],#[59392,(-22528),0,(-6144),(-6144),0,(-22528),61099]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[301056,16384,(-6144),0,0,(-6144),22528,(-6144)],#[65536,(-16384),6144,0,0,6144,(-16384),65536]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[39253,18773,8923,(-11557),(-11557),0,20480,40960],#[(-839680),(-819200),(-798720),(-787163),(-787163),(-807643),(-817493),(-837973)]],(-14),(-798720),2^60⟩,⟨EasternCensus.owner77,true,#[#[100937,32037,40960,50127,0,42277,62757,100937],#[(-62757),(-42277),201045,20480,0,(-20480),(-11557),(-32037)]],(-14),20480,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[14336,0,12288,0,0,12288,21845,16043],#[5803,0,9557,21845,23893,9557,21845,9557]],(-14),21845,2^60⟩,⟨EasternCensus.owner78,true,#[#[21309,6973,19261,6973,0,(-12288),9021,21309],#[(-2048),19261,187831,19261,16920,0,20090,0]],(-14),19261,2^60⟩),(⟨EasternCensus.owner81,false,#[#[214699,9899,(-18773),(-37205),(-37205),(-18773),9899,1707],#[(-1707),(-9899),18773,37205,37205,18773,(-9899),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[204800,0,(-18432),(-47104),(-47104),(-28672),0,(-8192)],#[8192,0,28672,47104,47104,18432,0,8192]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[72021,57344,30720,0,0,26624,57344,73728],#[(-73728),(-57344),(-26624),0,0,(-30720),(-57344),(-72021)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[73728,57344,26624,0,0,26624,57344,73728],#[(-73728),(-57344),(-26624),0,0,(-26624),(-57344),(-73728)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[49152,32768,16384,0,(-49152),(-32768),(-49152),(-65536)],#[0,(-16384),(-32768),(-16384),(-32768),(-81920),(-98304),(-114688)]],(-14),(-65536),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-42325),(-25941),23211,39595,23211,0,16384,32768],#[(-75093),(-58709),263851,2389,(-81920),(-32768),(-16384),0]],(-14),(-42325),2^60⟩)))
def bank5:Tariff:=.parity
def bank6:Tariff:=.one ⟨#[11,17,23,29,35,41,47,53,59],1,(-3)⟩ 5
def bank7:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-3)⟩ 14
def bank18:Tariff:=.frozen ⟨#[17,35,53],5,(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256730,155648,470016,183296,503808,395264,606208,164864,3118080,155648,305839,828416,929792,210944,3236864,495104,1309695,979285,578901,145408,4887552,490789,627517,401408,1423362,159403,6974464,280576,1298092,462848,299008,580608,6773760,32768,299008,445440,299009,32768,5152768,32768,1009666,3385344,307200,32768,7275520,183296,299008,445440,1046872,32768,4811776,529408,4963328,299008,446805,32768,8881152,32768,378880,299253,1257815],#[0,2849791,0,1544192,1544192,1939209,0,0,0,1544192,894976,602112,602112,897024,1544192,2889776,1927899,894976,360448,131072,131072,360448,903899,1961983,1544192,602112,131072,0,0,131072,602112,1544192,1544192,602112,131072,0,0,131072,602112,1544192,1918976,894976,360448,131072,131072,360448,894976,0,0,1551701,894976,602112,602112,894976,1555793,0,0,2866175,0,1545899,1545899,1930923,2866175,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,bank6,bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank15,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank18,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank24,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank27,bank28,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank30,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[],#[19],#[4,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[25],#[17],#[4,26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 8826633057181105722
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2340⟩),(8,⟨1,1,2048⟩,⟨1,1,(-2340)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m51,m51,m51,m51,m51,m51,m51,m51,m51,m51,m51,m2,m51,m51,m51,m51,m51,m52,m51,m51,m51,m51,m51,m4,m51,m51,m51,m51,m51,m5,m51,m51,m51,m51,m51,m7,m51,m51,m51,m51,m51,m9,m51,m51,m53,m51,m51,m10,m51,m51,m51,m51,m51,m8,m51,m50,m51,m51,m51,m12,m51,m51,m51,m51]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512,71680]) (.straight 1 2340 #[0,(-8190),(-16380),(-24570),(-32760),(-40950),(-49140),(-57330),(-65520),(-73710),(-81900)]) rfl rfl rfl EasternCensus.covers13,
BoundBooks.ordinary 5 bank5,
BoundBooks.ordinary 6 bank6,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840)]) (.straight 1 (-2340) #[0,8190,16380,24570,32760,40950]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-286379),(-339627),(-374784),(-367909),(-366592),(-366592),(-376832),(-411989),(-405114),(-356693),(-264533),(-172373),(-45397),(-80554),11606]) (.tiny #[(-36864),(-36864),(-24576),(-24576),(-24576),(-24576),(-12288),(-12288),0,0,12288,12288,24576,645120,903168]) rfl rfl rfl EasternCensus.covers54,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[(-135168),(-110592),(-170667),(-146091),(-136875),(-127659),(-103083),(-93867),(-69291),(-60075),(-50859),(-26283),(-17067),7509,16725]) (.tiny #[15019,6827,8192,0,(-8192),(-16384),(-15019),(-23211),(-31403),(-30038),(-38230),(-46422),(-45056),(-53248),4438]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[55296,(-2048),(-2048),(-4096),(-4096),(-4096),(-4096),(-6144),(-6144),(-6144),(-6144),(-6144),6144,6144,67243]) (.tiny #[57344,(-2048),(-2048),0,0,0,0,0,2048,2048,2048,2048,4096,4096,61440]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,311808,200192,(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart72f48269eb
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc2f98e9811
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,17,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,2,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner13,false,(Array.replicate 10 #[1869,1335,801,267,(-267),(-801),(-1335),(-1869)]),(-76),(-1602),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-1869),(-1335),(-801),(-267),267,801,1335,1869]),(-72),534,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-1869),(-1335),(-801),(-267),267,801,1335,1869]),(-44),2403,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[1869,1335,801,267,(-267),(-801),(-1335),(-1869)]),(-30),1335,2^60⟩)),((⟨EasternCensus.owner54,false,#[#[683399,671111,678648,686186,693724,693724,701262,771754],#[(-7538),(-7538),0,7538,132224,15076,424228,30151],#[(-22613),(-22613),(-12288),0,0,392854,0,(-12288)]],(-13),665109,2^60⟩,⟨EasternCensus.owner54,true,#[#[(-87495),29412,(-43748),(-21874),0,21874,43748,65621],#[(-81643),(-59769),64796,(-16022),5852,27726,49600,71474],#[(-38400),(-13824),19115,(-1536),88214,17429,(-1536),2198]],(-31),0,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[5075,3625,2175,725,(-725),(-2175),(-3625),(-5075)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[9450,6750,4050,1350,(-1350),(-4050),(-6750),(-9450)]),(-28),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner65,false,#[#[(-227328),(-159744),(-104448),(-61440),(-30720),(-12288),(-6144),0],#[678359,655042,0,43008,73728,521645,98304,104448]],(-26),98304,2^60⟩,⟨EasternCensus.owner65,true,#[#[6144,(-79872),12821,(-24576),(-24576),(-6144),0,6144],#[0,(-234391),(-228247),(-209815),(-203671),(-172951),(-154519),(-148375)]],(-16),(-228247),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-76586),(-54144),(-45952),(-30635),(-15317),0,15317,23509],#[(-100096),(-77653),(-69461),(-54144),1152,(-23509),(-8192),0],#[0,15317,39893,48085,61269,69461,91904,100096]],(-28),23509,2^60⟩,⟨EasternCensus.owner68,true,#[#[98304,90112,81920,57344,81387,8192,0,(-8192)],#[32768,8192,0,12117,(-32768),(-73728),(-81920),(-90112)],#[0,(-24576),(-32768),21995,(-27157),(-106496),(-114688),(-122880)]],(-14),(-8192),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[65003,0,0,0,0,0,0,65003],#[24043,0,0,0,0,0,0,24043]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[328661,60907,60907,60907,60907,60907,60907,60907],#[0,(-65003),(-65003),(-65003),(-65003),(-65003),(-65003),0],#[24043,0,0,0,0,0,0,24043]],(-21),0,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-622762),(-622762),(-622762),(-622762),(-622762),(-622762),(-622762),(-622762)],#[40427,0,0,0,0,0,0,40427],#[618154,618154,618154,618154,618154,618154,618688,618154]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[1559914,1559914,1559914,1559914,1559914,1559914,1559914,1559914],#[0,(-40427),(-40427),(-40427),(-40427),(-40427),(-40427),0],#[0,0,0,0,0,0,0,0]],(-21),1524095,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[(-81646),0,(-20459),(-4075),(-4075),286552,(-53227),(-67763)],#[(-81920),(-32768),0,216270,16384,585148,(-14535),(-47303)]],(-21),(-49331),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-68055),(-37584),(-4816),62354,64521,0,(-16384),(-49152)],#[(-837092),(-806621),(-692857),(-559618),(-556917),(-773853),(-806621),(-818189)]],(-21),(-804573),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-49152),0,24576,24576,0,(-49152),(-73728),(-49152)],#[(-142741),(-103915),(-79339),0,0,(-79339),(-103915),(-153067)]],(-19),(-125419),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-58496),(-49152),16917,24576,24576,0,(-24576),(-54763)],#[(-17899),(-49152),0,24576,24576,0,(-30187),(-54763)]],(-21),(-27115),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[0,0,10240,0,533,25109,533,0],#[130154,129621,119381,129621,130154,119914,130154,130154]],(-14),130154,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-10240),(-9707),533,(-9707),(-10240),0,(-10240),(-10240)],#[0,0,(-10240),0,(-533),(-10773),(-533),0]],(-14),(-10240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[1600661,1320618,1291946,1283754,1283754,1291946,1320618,1600661],#[50667,(-32768),0,(-2048),(-2048),(-10240),(-32768),(-61440)]],(-14),1281706,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,(-280043),(-308715),(-316907),(-316907),(-308715),(-280043),0],#[83435,0,22528,30720,30720,32768,0,83435]],(-14),(-286187),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[32235,0,(-20480),(-39230),(-26624),(-6144),0,32235],#[(-68416),(-47936),(-41792),(-10156),(-8706),(-27456),(-47936),(-68416)]],(-14),(-47936),2^60⟩,⟨EasternCensus.owner77,true,#[#[747178,686163,688320,688320,667840,688320,708800,747178],#[0,20480,40960,61440,40960,40960,43117,22637]],(-14),729280,2^60⟩),(⟨EasternCensus.owner78,false,#[#[12288,0,(-14869),0,0,12288,0,12288],#[(-14869),(-2581),(-14869),(-2581),0,168107,0,(-14869)]],(-14),(-2581),2^60⟩,⟨EasternCensus.owner78,true,#[#[2581,3115,2581,(-9707),(-12288),0,2581,2581],#[(-14869),(-14869),(-12288),0,(-533),(-14869),(-15403),(-14869)]],(-14),(-12288),2^60⟩)),((⟨EasternCensus.owner81,false,#[#[206315,0,(-28672),(-51200),(-51200),(-28672),0,206315],#[(-28672),0,28672,51200,51200,28672,0,9707]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-9707),0,(-18432),(-51200),(-51200),(-22528),0,(-9707)],#[9707,0,22528,51200,51200,28672,0,9707]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[30720,0,(-18432),(-49152),(-49152),(-18432),0,181739],#[(-14869),0,18432,49152,49152,18432,0,(-30720)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-181739),(-200171),(-230891),(-230891),(-200171),(-181739),(-166869)],#[(-14869),0,18432,49152,49152,18432,0,(-14869)]],(-14),(-181739),2^60⟩)))
def axisTuples4:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[0,(-16384),(-54677),(-103829),(-54677),255190,(-54677),(-103829)],#[(-262315),(-278699),(-327851),(-249131),(-262315),0,(-327851),(-366144)]],(-14),(-366144),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-122880),(-121194),(-104810),(-55658),(-10773),(-32768),(-16384),0],#[0,16384,32768,39274,88426,104810,121194,122880]],(-14),0,2^60⟩)
def bank5:Tariff:=.parity
def bank6:Tariff:=.one ⟨#[11,17,23,29,35,41,47,53,59],1,(-3)⟩ 5
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.frozen ⟨#[17,35,53],5,(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,251458,155648,480256,183296,502293,1120448,614868,164864,3118080,155648,674816,826901,1016790,216555,3236864,1120448,1310233,938519,569386,1120447,4887552,1120448,607275,694188,1347010,145408,6974464,(-7659),1177858,466944,297493,579093,6773760,32768,374293,449536,1120452,32768,5152768,32768,1120451,3385344,327680,32768,7275520,183296,1120450,449536,1001028,32768,4811776,527893,4963328,1120448,460800,32768,8881152,32768,485376,1448129,1120449],#[0,2852500,0,1545707,1545707,1941504,0,0,0,1575273,890880,602112,602112,890880,1545707,2881450,1937769,890880,360448,131072,131072,360448,890880,1941504,1545707,602112,131072,0,0,131072,602112,1545707,1545707,602112,131072,0,0,131072,602112,1545707,0,890880,360448,131072,131072,360448,905216,0,0,1546240,890880,602112,602112,890880,1546240,0,0,2876963,1939455,1545707,1545707,1937769,2863465,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,bank6,bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank18,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank27,bank28,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank30,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1 axisTuples4.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,10,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9114862333821189690
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-534)⟩,⟨1,1,534⟩),(8,⟨1,1,534⟩,⟨1,1,(-534)⟩),(10,⟨1,1,(-1450)⟩,⟨1,1,(-2700)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m54,m54,m54,m54,m54,m54,m54,m54,m54,m54,m54,m2,m54,m54,m54,m54,m54,m52,m54,m54,m54,m54,m54,m4,m54,m54,m54,m54,m54,m5,m54,m54,m54,m54,m54,m7,m54,m54,m54,m54,m54,m9,m54,m54,m55,m54,m54,m10,m54,m54,m54,m54,m54,m8,m54,m50,m54,m54,m54,m12,m54,m54,m54,m54]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-534) #[0,1869,3738,5607,7476,9345,11214,13083,14952,16821,18690]) (.straight 1 534 #[0,(-1869),(-3738),(-5607),(-7476),(-9345),(-11214),(-13083),(-14952),(-16821),(-18690)]) rfl rfl rfl EasternCensus.covers13,
BoundBooks.ordinary 5 bank5,
BoundBooks.ordinary 6 bank6,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 534 #[0,(-1869),(-3738),(-5607),(-7476),(-9345)]) (.straight 1 (-534) #[0,1869,3738,5607,7476,9345]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[675861,663573,663573,671110,678648,686186,686186,693724,701262,708799,708800,716338,723875,731413,801905]) (.tiny #[(-169138),(-147264),(-125391),(-103517),(-81643),(-59770),(-37896),(-16022),5852,27726,49599,71473,93347,115221,137095]) rfl rfl rfl EasternCensus.covers54,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 (-1450) #[0,5075,10150,15225,20300]) (.straight 1 (-2700) #[0,9450,18900,28350,37800]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-176682),(-154240),(-146048),(-130731),(-115413),(-100096),(-84779),(-76587),(-54144),(-45952),(-30635),(-15317),0,15317,23509]) (.tiny #[131072,106496,98304,90112,65536,24576,16384,8192,(-16384),(-24576),(-65536),(-73728),(-81920),(-90112),(-98304)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,60907,(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-622762),(-622762),(-4608)]) (.straight 1 0 #[0,1559914,1519487,1519487]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.1 axisTuples4.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartc2f98e9811
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart365e8652cc
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,17,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,2,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,16,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner8,false,(Array.replicate 11 #[(-2730),(-1950),(-1170),(-390),390,1170,1950,2730]),(-79),902,2^60⟩,⟨EasternCensus.owner8,true,(Array.replicate 11 #[798,570,342,114,(-114),(-342),(-570),(-798)]),(-87),(-742),2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[2415,1725,1035,345,(-345),(-1035),(-1725),(-2415)]),(-76),(-2070),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-2415),(-1725),(-1035),(-345),345,1035,1725,2415]),(-72),690,2^60⟩)),((⟨EasternCensus.owner24,false,(Array.replicate 9 #[(-5880),(-4200),(-2520),(-840),840,2520,4200,5880]),(-66),2520,2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[1358,970,582,194,(-194),(-582),(-970),(-1358)]),(-70),(-1358),2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-8176),(-5840),(-3504),(-1168),1168,3504,5840,8176]),(-44),10512,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[3927,2805,1683,561,(-561),(-1683),(-2805),(-3927)]),(-30),2805,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner54,false,#[#[2313086,2325374,2329533,2313086,2337662,2324750,2349326,2361614],#[(-2207531),(-2220443),(-2195867),(-2183579),(-2159003),(-2171915),(-2147339),(-2135051)],#[(-118131),(-142707),(-118131),(-105843),0,(-80877),(-94179),(-106467)]],(-19),0,2^60⟩,⟨EasternCensus.owner54,true,#[#[(-122880),(-98304),0,(-49152),(-24576),0,24576,49152],#[(-98304),(-73728),43225,(-24576),0,24576,49152,73728],#[(-246384),(-221808),(-73861),(-172656),0,(-123504),(-98928),(-74352)]],(-31),(-109680),2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[14294,10210,6126,2042,(-2042),(-6126),(-10210),(-14294)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-122880),(-55296),0,72081,73728,92160,98304,92160],#[(-3220924),(-3153340),(-2392449),(-3055036),(-2793476),(-3005884),(-2999740),(-3005884)]],(-26),(-2907580),2^60⟩,⟨EasternCensus.owner65,true,#[#[19841,(-116736),(-98304),(-55296),(-24576),(-6144),0,17094],#[(-23238),(-6144),0,119322,73728,92160,110592,116736]],(-16),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-74914),(-54957),(-46765),(-26809),0,(-5805),14151,22343],#[(-119600),(-99643),(-91451),(-71495),(-58683),(-50491),(-30535),(-22343)],#[(-2989676),(-2969720),(-2961528),(-2936952),(-2928760),(-2920568),(-2900611),(-2892419)]],(-28),(-2989676),2^60⟩,⟨EasternCensus.owner68,true,#[#[22105,8757,(-4591),0,45,(-13303),(-26651),(-40000)],#[43646,30297,16949,21540,13348,0,(-13348),(-26697)],#[70342,56994,43646,125330,40045,26697,13348,0]],(-14),60594,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-4096),(-3087),(-4096),(-3087),(-3087),(-3087),(-3087),(-2079)],#[53557,(-1009),0,3940,0,0,1009,65323],#[14844,0,(-1009),0,0,0,0,21150]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,229,0,0,0,261198],#[56244,0,0,0,0,0,1195,53497],#[(-1971611),(-1989826),(-1989826),(-1989668),(-1989826),(-1989826),(-1989826),(-1972756)]],(-21),(-1985730),2^60⟩),(⟨EasternCensus.owner72,false,#[#[28372,30284,30576,30868,31159,31743,31743,33655],#[0,(-29990),(-29698),(-27786),(-26139),(-27202),(-26619),11766],#[(-9149),(-8565),0,(-6361),(-5494),(-5494),(-3161),(-2842)]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[584,584,561,0,0,0,(-159),32091],#[33852,0,(-561),(-173),(-561),(-719),(-1144),31105],#[584,584,3745,159,0,0,0,(-561)]],(-21),4047,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-77663),(-1710),(-6029),59863,66601,0,41710,(-44243)],#[(-98304),(-49152),(-16384),0,208758,(-16384),(-44243),(-54598)]],(-21),(-42195),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-2943886),(-2914756),(-2881988),(-2808500),(-2805094),(-2868925),(-2885309),(-2918077)],#[(-36986),0,107123,247269,251798,32768,0,(-3321)]],(-21),(-2866877),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-73728),(-24046),0,0,(-24576),(-12263),(-42845),(-67421)],#[(-19219),18269,42845,42845,18269,0,0,(-24576)]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-70357),(-73728),(-12421),0,0,(-24523),(-49099),(-76176)],#[95003,(-73728),(-24576),172815,0,27435,(-51653),(-76176)]],(-21),(-73104),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-2131426),(-2135428),(-2125188),(-2135428),(-2133781),(-2123541),(-2119877),(-2119661)],#[(-15767),(-15551),(-11887),(-1647),0,(-10240),0,(-4001)]],(-14),(-2135428),2^60⟩,⟨EasternCensus.owner75,true,#[#[10628,388,10628,388,0,10240,0,7881],#[2747,10628,388,11317,10240,0,10240,0]],(-14),10628,2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,28672,0,2048,2048,0,22528,310044],#[52518,(-20480),3057,0,0,2048,(-20480),64284]],(-14),2048,2^60⟩,⟨EasternCensus.owner76,true,#[#[362001,85768,57096,59144,59144,57096,79624,57096],#[0,(-79624),(-57096),(-59144),(-59144),(-57096),(-79624),(-2747)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[11681,(-8799),7485,(-12995),7485,0,(-13303),15455],#[(-7177),13303,0,(-7485),12995,(-7485),8799,(-11681)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[7494,(-17819),(-476),(-20956),(-476),0,(-12244),9458],#[(-8712),11768,(-476),0,20480,0,17344,10478]],(-14),(-476),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-2148231),(-2147325),(-2140110),(-2152398),(-2148753),(-2136465),(-2148753),(-2136465)],#[(-10860),1428,(-10860),1428,7810,(-7215),0,906]],(-14),(-2147325),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,3664,3880,(-8408),(-8796),3492,(-8796),(-749)],#[2364,19355,(-1877),10411,12072,(-2264),0,1616]],(-14),1615,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[1980412,1991448,1973016,1951496,1951496,1973016,1991448,1992178],#[(-1992178),(-1991448),(-1973016),(-1951496),(-1951496),(-1971821),(-1991448),(-1980412)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[202504,0,(-17423),(-39951),(-39951),(-17423),0,0],#[0,0,17423,39951,39951,17423,0,3150]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[13540,0,(-18432),(-49152),(-49152),(-19441),0,183068],#[(-25306),0,19441,49152,49152,18432,0,(-13540)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-21426),(-39858),(-70578),(-70578),(-39858),(-21426),153756],#[(-2045952),(-2027272),(-2008840),(-1978120),(-1978120),(-2008840),(-2027272),(-2048699)]],(-14),(-2048699),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[101846,85462,81920,65536,16384,32768,16384,0],#[16384,0,(-16384),0,13997,(-65536),(-69078),(-85462)]],(-14),16384,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-69081),(-52697),(-36313),24396,0,(-16384),0,3542],#[(-23471),(-19929),(-3545),(-19929),0,16384,32768,49152]],(-14),(-19929),2^60⟩))
def bank6:Tariff:=.one ⟨#[11,17,23,29,35,41,47,53,59],1,(-3)⟩ 5
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],(-3),(-7)⟩ 14
def bank18:Tariff:=.frozen ⟨#[17,35,53],5,(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,141344,251926,158189,473869,183296,506797,2745034,625399,164864,3118080,155648,777227,828888,938498,152562,3236864,215039,(-1541893),896959,(-1541895),204552,4887552,419235,(-1541895),(-1511798),(-1541889),2148105,6974464,152654,1354180,465339,361487,583456,6773760,32768,384173,447931,1921862,32768,5152768,32768,996363,3385344,250104,32768,7275520,183296,1151676,(-1541895),1028702,32768,4811776,532256,4963328,500739,(-1541896),32768,8881152,32768,(-1541896),1370942,(-1541893)],#[0,2844441,0,1535658,1535270,1931225,0,0,0,1553015,890880,602112,602112,890880,1536176,2860018,0,891889,360448,131072,131072,360448,895527,1935105,1541897,602112,131072,0,0,131072,602112,1539151,1543542,602112,131072,0,0,131072,602112,1542794,1932599,894225,361009,131300,131072,360448,893085,0,0,1547206,894777,602112,602112,894093,1548277,0,0,2882841,1936479,1547422,1547036,1938160,2858266,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank6,bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank15,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank18,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank27,bank28,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank30,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5,10],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,26],#[],#[],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9114863433332751930
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,780⟩,⟨1,1,(-228)⟩),(4,⟨1,1,(-690)⟩,⟨1,1,690⟩),(5,⟨1,1,1680⟩,⟨1,1,(-388)⟩),(8,⟨1,1,2336⟩,⟨1,1,(-1122)⟩),(10,⟨1,1,(-4084)⟩,⟨1,1,(-4096)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m56,m56,m56,m56,m56,m56,m56,m56,m56,m56,m56,m2,m56,m56,m56,m56,m56,m52,m56,m56,m56,m56,m56,m4,m56,m56,m56,m56,m56,m5,m56,m56,m56,m56,m56,m7,m56,m56,m56,m56,m56,m9,m56,m56,m41,m56,m56,m10,m56,m56,m56,m56,m56,m8,m56,m50,m56,m56,m56,m12,m56,m56,m56,m56]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 780 #[0,(-2730),(-5460),(-8190),(-10920),(-13650),(-16380),(-19110),(-21840),(-24570),(-27300),(-30030)]) (.straight 1 (-228) #[0,798,1596,2394,3192,3990,4788,5586,6384,7182,7980,8778]) rfl rfl rfl EasternCensus.covers8,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-690) #[0,2415,4830,7245,9660,12075,14490,16905,19320,21735,24150]) (.straight 1 690 #[0,(-2415),(-4830),(-7245),(-9660),(-12075),(-14490),(-16905),(-19320),(-21735),(-24150)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1680 #[0,(-5880),(-11760),(-17640),(-23520),(-29400),(-35280),(-41160),(-47040),(-52920)]) (.straight 1 (-388) #[0,1358,2716,4074,5432,6790,8148,9506,10864,12222]) rfl rfl rfl EasternCensus.covers24,
BoundBooks.ordinary 6 bank6,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2336 #[0,(-8176),(-16352),(-24528),(-32704),(-40880)]) (.straight 1 (-1122) #[0,3927,7854,11781,15708,19635]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[105555,92643,104931,105555,92643,117219,104307,128883,141171,165747,152835,177411,189699,214275,226563]) (.straight 1 24576 #[0,(-122880),(-221184),(-467568)]) rfl rfl rfl EasternCensus.covers54,
PrefixBooks.axes 10 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-4084) #[0,14294,28588,42882,57176]) (.straight 1 (-4096) #[0,14336,28672,43008,57344]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[(-194514),(-174557),(-166365),(-146409),(-138216),(-125405),(-105449),(-97257),(-77300),(-69108),(-56296),(-36340),(-28148),(-8192),0]) (.tiny #[65751,52402,39054,25706,12358,16949,8757,(-4592),(-17940),(-31288),(-26697),(-26652),(-40000),(-53348),(-66697)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[49461,(-5105),(-4096),(-5105),(-4096),(-4096),(-4096),(-4096),(-3088),(-3087),(-3087),(-3087),(-2079),(-1070),63244]) (.straight 1 0 #[0,0,0,(-1989826)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[28372,(-1618),(-1326),586,878,1169,1461,1753,2045,3957,4540,4541,5124,7036,45421]) (.tiny #[34436,584,23,23,0,(-561),(-561),(-561),(-720),(-1144),(-1144),(-1144),(-1303),30946,63196]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137571+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart365e8652cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharteaec9c1403
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,17,23,29,35,41,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,2,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner13,false,(Array.replicate 10 #[5572,3980,2388,796,(-796),(-2388),(-3980),(-5572)]),(-76),(-4776),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-72),2048,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-5572),(-3980),(-2388),(-796),796,2388,3980,5572]),(-44),7164,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-30),5120,2^60⟩)),((⟨EasternCensus.owner53,false,(Array.replicate 4 #[(-5348),(-3820),(-2292),(-764),764,2292,3820,5348]),(-23),(-3048),2^60⟩,⟨EasternCensus.owner53,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-31),1536,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[798,570,342,114,(-114),(-342),(-570),(-798)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[798,570,342,114,(-114),(-342),(-570),(-798)]),(-28),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner65,false,#[#[12174,214926,262810,208782,208782,227214,233358,239502],#[251319,(-405504),0,(-20480),(-104903),(-258048),(-251904),(-245760)]],(-26),(-12402),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-215040),(-11150),(-92160),(-18432),(-18432),0,6144,12288],#[(-259982),(-311865),(-305721),(-194219),(-134827),(-139833),(-109113),155762]],(-16),(-299577),2^60⟩),(⟨EasternCensus.owner67,false,#[#[80896,72704,65455,63862,52484,60676,72704,80896],#[(-8192),7639,12028,20220,12028,341886,0,(-8192)]],(-14),72704,2^60⟩,⟨EasternCensus.owner67,true,#[#[3608,(-4096),0,(-13426),(-38002),1593,(-5234),3608],#[(-489586),(-527588),(-187229),(-494820),(-503012),(-527588),(-528725),(-536430)]],(-14),(-532822),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-118101),(-88178),(-58254),(-25486),(-25486),(-40960),(-16384),(-8192)],#[(-101717),(-71794),(-68949),(-39026),(-9102),(-24576),0,8192],#[(-109909),(-85333),(-77141),(-52565),(-27989),(-19797),(-8192),0]],(-28),(-109909),2^60⟩,⟨EasternCensus.owner68,true,#[#[16156,8192,0,(-8192),(-16156),(-24348),(-32540),16156],#[(-16156),(-24348),(-32313),(-40505),(-48697),(-56889),(-64853),(-73045)],#[(-354532),(-378555),(-386519),(-305737),(-402903),(-411095),(-419060),(-390940)]],(-14),(-427252),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-551822),(-551822),(-551822),(-551822),(-551822),(-551822),(-551822),(-551822)],#[605070,547726,547726,547726,547726,547726,547726,605070],#[16384,0,0,16384,16384,0,0,16384]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[57344,0,0,0,0,0,0,57344],#[460686,460686,460686,460686,460686,460686,460686,460686]],(-21),464782,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[720782,720782,720782,720782,720782,720782,720782,720782],#[32768,0,0,0,0,0,0,32768],#[0,0,0,0,0,8192,0,0]],(-21),725390,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[32768,0,0,0,0,0,0,32768],#[0,0,0,0,0,8192,0,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-30037),(-16449),17099,8127,(-15214),0,0,(-24576)],#[(-73728),(-24576),0,0,(-24576),(-9362),110137,(-32703)]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-183410),(-59392),(-43008),(-35954),(-35954),(-35954),(-44081),(-68657)],#[(-15214),(-49152),21683,24576,114753,0,(-8127),(-8127)]],(-21),(-41009),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[333710,328021,338261,328021,328021,338261,334848,333710],#[(-11150),(-12288),(-15701),(-5461),(-5461),(-15701),(-5461),0]],(-14),322560,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-4551),(-10240),0,(-10240),(-10240),(-4551),(-14791),(-4551)],#[(-88633),(-78393),(-88633),(-79531),(-81579),(-93184),(-82944),(-88633)]],(-14),(-93184),2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,22528,0,8192,8192,0,28672,0],#[59392,(-22528),0,(-8192),(-8192),0,(-22528),59392]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[750478,773006,750478,758670,758670,750478,779150,750478],#[664462,582542,605070,596878,596878,605070,582542,664462]],(-14),1355548,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[57344,23438,20480,0,0,16384,36864,57344],#[(-13426),7054,27534,43918,44146,23438,20480,0]],(-14),43918,2^60⟩,⟨EasternCensus.owner77,true,#[#[57344,12288,(-8192),0,0,(-4096),16384,57344],#[(-36864),(-16384),4096,0,0,8192,(-12288),(-7964)]],(-14),0,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-1138),(-15474),(-3186),(-15474),(-15474),(-3186),0,(-1138)],#[(-129479),(-130617),(-127431),(-115143),(-115143),(-127431),(-115143),(-118329)]],(-14),(-130617),2^60⟩,⟨EasternCensus.owner78,true,#[#[313344,299008,311296,299008,299008,306745,301056,313344],#[(-6599),5689,0,7737,11150,(-4551),9785,(-4551)]],(-14),306745,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[204800,0,(-12288),(-40960),(-40960),(-24576),0,(-8192)],#[8192,0,24576,40960,40960,12288,0,(-28672)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[740238,748430,723854,707470,707470,723854,748430,777102],#[0,28672,53248,69632,69632,53248,28672,36864]],(-14),777102,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-392078),(-408462),(-426894),(-451470),(-451470),(-426894),(-408462),(-228238)],#[392078,408462,426894,451470,451470,426894,408462,392078]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[163840,(-16384),(-34816),(-59392),(-59392),(-28672),(-16384),0],#[0,16384,28672,59392,59392,34816,16384,0]],(-14),0,2^60⟩)))
def axisTuples4:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[36734,49152,32768,16384,(-32768),(-16384),0,(-16384)],#[0,(-16384),0,16384,0,(-49152),(-65536),(-53118)]],(-14),(-16384),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-16384),0,72590,80782,43691,60075,81676],#[(-76459),(-60075),(-43691),(-60075),37092,0,16384,0]],(-14),0,2^60⟩)
def bank5:Tariff:=.parity
def bank6:Tariff:=.one ⟨#[11,17,23,29,35,41,47,53,59],1,(-3)⟩ 5
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank18:Tariff:=.frozen ⟨#[17,35,53],5,(-3)⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,(-163840),0,19245,17424,(-65536),0,0,0,28867,293222,455241,453421,287760,15604,(-24121),(-47884),296862,(-32768),903526,901705,670509,291856,(-32768),0,0,907166,1233026,1231206,901705,16384,17424,0,0,908987,1234846,32768,903526,16384,0,(-147456),302324,681431,908987,907166,675970,293222,0,0,(-98304),302324,0,0,0,43138,0,0,(-98),(-30590),(-14206),30167,(-16937),(-33321),0],#[0,(-1570491),0,(-1208775),(-1208548),(-1336661),0,0,0,(-1204842),(-807367),(-577764),(-577536),(-806684),(-1439419),(-1442150),(-1554107),(-1488571),(-295140),0,228,(-294457),(-1406651),(-1321318),(-1208775),(-577764),0,0,393671,683,(-576626),(-1207182),(-1208548),(-577536),228,393671,393899,910,(-576398),(-1206955),(-1354866),(-806684),(-1439419),683,910,(-293774),(-805547),0,0,(-1206727),(-806229),(-576626),(-576398),(-805547),(-1423588),0,0,(-1439972),(-1337344),(-1207182),(-1206955),(-1407204),(-1439972),0],(-7),(-7),(-1403108)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,255772,155648,470016,183296,503808,394988,607120,164864,3118080,155648,904080,904079,904079,(-396174),3236864,904078,1347716,904080,904078,904078,4887552,458752,904078,784595,904081,904078,6974464,(-244622),1346904,460800,904078,580608,6773760,32768,408576,443392,524745,32768,5152768,32768,904081,904081,904078,32768,7275520,183296,1153481,904078,904081,32768,4811776,529408,4963328,503808,479232,32768,8881152,32768,904078,1589608,904080],#[0,2790837,0,1544192,1544192,1940138,0,0,0,1548353,897024,602112,602112,897024,1544192,2882541,1926713,897024,360448,131072,131072,360448,901120,1954570,1544192,602112,131072,0,0,131072,602112,1544192,1544192,602112,131072,0,0,131072,602112,1544192,1921933,897024,360448,131072,131072,360448,897024,0,0,1545330,897024,602112,602112,897024,1562622,0,0,2884722,1938546,1544192,1544192,1957659,2883582,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,bank6,bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank18,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank27,bank28,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank30,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1 axisTuples4.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,10,20],#[],#[],#[],#[4,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158512598046146557,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332817466
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1592)⟩,⟨1,1,2048⟩),(8,⟨1,1,1592⟩,⟨1,1,(-2048)⟩),(9,⟨1,1,1528⟩,⟨1,1,0⟩),(10,⟨1,1,(-228)⟩,⟨1,1,(-228)⟩)]
theorem extraOK:∀i s:Cell,(i=44 → s≠1 ∧ s≠16 ∧ s≠40 ∧ s≠58) → chart.extra i s=true:=by
 have blocked44:∀s:Cell,s≠1 ∧ s≠16 ∧ s≠40 ∧ s≠58 → chart.extra 44 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠44 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h44
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq44) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m2,m57,m57,m57,m57,m57,m52,m57,m57,m57,m57,m57,m4,m57,m57,m57,m57,m57,m5,m57,m57,m57,m57,m57,m7,m57,m57,m57,m57,m57,m9,m57,m57,m58,m57,m57,m10,m57,m57,m57,m57,m57,m8,m57,m50,m57,m57,m57,m12,m57,m57,m57,m57]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1592) #[0,5572,11144,16716,22288,27860,33432,39004,44576,50148,55720]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512),(-71680)]) rfl rfl rfl EasternCensus.covers13,
BoundBooks.ordinary 5 bank5,
BoundBooks.ordinary 6 bank6,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1592 #[0,(-5572),(-11144),(-16716),(-22288),(-27860)]) (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1528 #[0,(-5348),(-10696),(-16044),(-21392)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers53,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 (-228) #[0,798,1596,2394,3192]) (.straight 1 (-228) #[0,798,1596,2394,3192]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-219818),(-189895),(-187050),(-157127),(-127204),(-142677),(-118101),(-109909),(-85333),(-77141),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[0,(-8192),(-16157),(-24349),(-32541),(-40733),(-48697),(-56889),(-65081),(-73045),(-81237),(-89429),(-97393),(-105585),(-56889)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-551822),(-4096),(-4096)]) (.straight 1 0 #[0,0,0,460686]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,720782,720782,720782]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.1 axisTuples4.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharteaec9c1403
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart69e2bdac71
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,15,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,3,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[6144,(-8192),(-2048),0,12288,(-8192),(-4096),6144],#[(-90112),(-83968),(-81920),128000,201728,486400,(-114688),0]],(-6),(-90112),2^60⟩,⟨EasternCensus.owner35,true,#[#[0,6144,8192,6144,6144,(-4096),(-2048),0],#[304640,306688,582144,727552,300544,296448,302592,304640]],(-14),304640,2^60⟩),(⟨EasternCensus.owner42,false,#[#[(-105984),(-87040),(-68096),(-10752),(-18944),0,18944,31232],#[(-87040),(-68096),(-49152),151552,0,18944,37888,50176],#[(-137216),(-118272),(-99328),(-70656),(-50176),(-31232),(-12288),0]],(-30),(-51712),2^60⟩,⟨EasternCensus.owner42,true,#[#[8192,(-4096),4096,8192,0,(-12288),(-24576),(-20480)],#[(-482816),(-495104),(-486912),(-482816),(-491008),(-503296),(-515584),(-511488)],#[20480,8192,12288,16384,12288,0,(-12288),0]],(-20),(-503296),2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-215040),(-147456),(-92160),(-49152),(-18432),0,6144,36864],#[367616,(-325632),(-270336),86016,0,206848,(-147456),(-141312)]],(-26),(-135168),2^60⟩,⟨EasternCensus.owner65,true,#[#[624128,642560,785920,667136,697856,728576,747008,753152],#[(-92160),(-86016),(-55296),(-24576),36864,0,18432,337920]],(-16),667136,2^60⟩),(⟨EasternCensus.owner69,false,#[#[8192,0,(-8192),0,(-8192),(-16384),(-24576),(-32768)],#[32768,24576,16384,8192,0,8192,0,(-8192)]],(-14),0,2^60⟩,⟨EasternCensus.owner69,true,#[#[177152,151552,126976,102400,61440,32768,24576,0],#[200192,192000,167424,138752,97792,73216,48640,23040]],(-10),232960,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,(Array.replicate 3 #[0,0,0,0,0,0,0,0]),(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[65536,65536,65536,65536,65536,65536,65536,65536],#[(-65536),(-65536),(-65536),(-65536),(-59392),(-65536),(-65536),0],#[24576,0,0,24576,24576,0,0,24576]],(-21),4096,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,18432,18432,0,0,40960],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[1023488,1000960,1000960,1000960,1000960,1000960,1000960,1023488],#[0,0,0,0,0,0,0,0]],(-21),1005568,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[33280,22016,54784,71168,71168,341504,33280,33280],#[22528,(-32768),0,16384,16384,16384,0,(-21504)]],(-21),51712,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-115712),(-66560),0,15360,61440,31744,15360,(-17408)],#[0,(-20480),12288,28672,28672,12288,(-20480),28672]],(-21),13312,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-40960),(-24576),0,0,0,(-24576),(-49152),(-24576)],#[(-98304),(-49152),(-24576),0,65536,(-24576),(-49152),(-49152)]],(-19),(-46080),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-40960),(-86016),0,(-12288),(-12288),31744,(-36864),(-36864)],#[(-150016),(-199168),(-150016),(-35328),(-35328),(-125440),(-150016),(-150016)]],(-21),(-159232),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[835072,837120,826880,826880,826880,837120,835072,835072],#[0,0,(-2048),8192,8192,8192,(-2048),0]],(-14),835072,2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,2048,12288,2048,2048,10240,0,10240],#[(-10240),0,(-10240),(-2048),(-2048),(-12288),(-2048),(-10240)]],(-14),0,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-801280),(-1088000),(-1110528),(-1108480),(-1108480),(-1110528),(-1081856),(-1059328)],#[1059328,1088000,1110528,1108480,1108480,1110528,1088000,1171968]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,2048,2048,0,28672,309248],#[(-51200),(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[1016320,995840,946688,954880,954880,975360,995840,1016320],#[(-40960),(-20480),0,20480,28672,204800,8192,0]],(-14),975360,2^60⟩,⟨EasternCensus.owner77,true,#[#[61440,8192,(-12288),0,0,(-12288),8192,61440],#[0,20480,40960,28672,28672,40960,20480,0]],(-14),28672,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-12288),(-24576),(-12288),(-12288),0,0,0],#[389632,389632,389632,401920,401920,414208,401920,389632]],(-14),389632,2^60⟩,⟨EasternCensus.owner78,true,#[#[12288,0,12288,0,0,12288,12288,12288],#[0,0,0,12288,12288,0,12288,0]],(-14),12288,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-10240),0,(-28672),(-51200),(-51200),(-28672),0,(-10240)],#[10240,0,28672,51200,51200,28672,0,10240]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[178176,(-28672),(-57344),(-79872),(-79872),(-57344),(-28672),0],#[0,28672,57344,79872,79872,57344,28672,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[1237504,1223168,1192448,1161728,1161728,1192448,1223168,1237504],#[(-75776),(-61440),(-30720),0,0,(-30720),(-61440),(-75776)]],(-14),1161728,2^60⟩,⟨EasternCensus.owner82,true,#[#[45056,30720,0,(-30720),(-30720),0,30720,45056],#[0,14336,45056,75776,75776,45056,14336,0]],(-14),45056,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[0,(-16384),(-56320),(-39936),(-23552),(-7168),(-23552),(-63488)],#[56320,39936,0,16384,32768,303616,32768,(-7168)]],(-14),(-7168),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-39936),(-23552),0,49152,98304,125952,142336,125952],#[(-109568),(-125952),(-98304),(-49152),0,23552,39936,56320]],(-14),16384,2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,488448,183296,2048000,397312,604160,164864,3118080,155648,1415680,826368,2850816,221184,1415680,178688,1415680,925696,1415680,(-963072),4887552,1415680,604160,788480,1204224,116736,6974464,1415680,1415680,466944,296960,578560,6773760,32768,1415680,449536,1437184,32768,5152768,32768,986112,3385344,1415680,32768,7275520,183296,1144832,449536,1415680,32768,4811776,527360,4963328,501760,489472,32768,8881152,32768,450560,1456128,1415680],#[0,2853888,1943552,0,1546240,1975296,0,0,0,1548288,890880,602112,602112,890880,1546240,2853376,1943552,890880,360448,131072,131072,360448,890880,1947648,1546240,602112,131072,0,0,131072,602112,1546240,1546240,602112,131072,0,0,131072,602112,1546240,0,890880,360448,131072,131072,360448,890880,0,0,1546240,890880,602112,602112,890880,1564672,0,0,2925568,0,1546240,1546240,1991680,2905088,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank18,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank27,bank28,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank30,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1 axisTuples3.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[],#[],#[],#[],#[],#[14],#[15],#[],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957669477942
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= []
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m59,m59,m59,m59,m59,m59,m59,m16,m59,m59,m59,m2,m59,m59,m59,m53,m59,m60,m59,m59,m59,m59,m59,m4,m59,m59,m59,m59,m59,m5,m59,m59,m59,m59,m59,m7,m59,m59,m59,m59,m59,m9,m59,m59,m55,m59,m59,m10,m59,m59,m59,m59,m59,m8,m59,m50,m59,m59,m59,m12,m59,m59,m59,m59]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-193024),(-174080),(-155136),(-136192),(-117248),(-87040),(-68096),(-55808),(-36864),(-17920),18944,31232,50176,69120,81408]) (.tiny #[(-474624),(-486912),(-499200),(-491008),(-486912),(-495104),(-507392),(-519680),(-515584),(-507392),(-515584),(-527872),(-540160),(-536064),(-531968)]) rfl rfl rfl EasternCensus.covers42,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,65536,0,0]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.straight 1 0 #[0,0,1000960,1000960]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.1 axisTuples3.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart69e2bdac71
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fad79c9b9
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,15,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,24,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner7,false,(Array.replicate 12 #[(-5488),(-3920),(-2352),(-784),784,2352,3920,5488]),(-73),(-8896),2^60⟩,⟨EasternCensus.owner7,true,(Array.replicate 12 #[0,0,0,0,0,0,0,0]),(-91),512,2^60⟩),(⟨EasternCensus.owner11,false,(Array.replicate 8 #[(-2359),(-1685),(-1011),(-337),337,1011,1685,2359]),(-56),0,2^60⟩,⟨EasternCensus.owner11,true,(Array.replicate 8 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-68),12288,2^60⟩)),((⟨EasternCensus.owner24,false,(Array.replicate 9 #[(-11788),(-8420),(-5052),(-1684),1684,5052,8420,11788]),(-60),(-5052),2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[1120,800,480,160,(-160),(-480),(-800),(-1120)]),(-70),(-1120),2^60⟩),(⟨EasternCensus.owner35,false,#[#[(-4498),0,6144,8192,8273,0,16786,(-24576)],#[(-247258),(-241114),(-236616),0,70468,358339,(-253000),302232]],(-6),(-239066),2^60⟩,⟨EasternCensus.owner35,true,#[#[344204,350348,352396,350348,349986,352193,331916,356691],#[(-137940),(-135892),168649,(-144084),(-154324),(-156372),(-150228),(-140184)]],(-14),196024,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-8946),(-6390),(-3834),(-1278),1278,3834,6390,8946]),(-61),15594,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-51),1476,2^60⟩),(⟨EasternCensus.owner42,false,#[#[(-443648),(-354131),(-402688),(-343907),(-367292),(-365824),(-369920),(-382208)],#[(-1018021),(-997541),(-977061),(-929377),(-941665),(-392263),(-944293),(-956581)],#[(-73728),(-53248),(-32768),(-12288),0,258715,0,(-12288)]],(-24),(-1396133),2^60⟩,⟨EasternCensus.owner42,true,#[#[(-4096),0,14944,29888,33984,38080,42176,57120],#[(-46272),(-42176),(-38080),(-23136),147166,(-4096),0,4096],#[(-42176),(-38080),(-31328),(-16384),6103,0,4096,10848]],(-26),4096,2^60⟩)),((⟨EasternCensus.owner52,false,(Array.replicate 4 #[(-11690),(-8350),(-5010),(-1670),1670,5010,8350,11690]),(-13),(-25184),2^60⟩,⟨EasternCensus.owner52,true,(Array.replicate 4 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-35),1376,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[(-11690),(-8350),(-5010),(-1670),1670,5010,8350,11690]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-28),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-11690),(-8350),(-5010),(-1670),1670,5010,8350,11690]),(-35),890,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-35),2540,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-11690),(-8350),(-5010),(-1670),1670,5010,8350,11690]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-239616),(-172032),(-116736),(-42102),(-43008),(-24576),(-18432),0],#[(-122880),(-55296),0,596265,222740,92160,110592,116736]],(-26),98304,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-6144),0,43008,73728,92160,109141,115285,121429],#[(-29269),(-23125),(-16981),0,65728,105362,92160,98304]],(-16),98304,2^60⟩),(⟨EasternCensus.owner69,false,#[#[(-14653),(-22845),(-30140),(-24576),0,8192,0,8192],#[0,8192,0,24576,32768,38332,31037,22845]],(-14),8192,2^60⟩,⟨EasternCensus.owner69,true,#[#[49152,24576,0,0,(-85375),(-109951),(-134527),(-175487)],#[142719,101759,77183,52607,11647,(-32768),(-57344),(-81920)]],(-10),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[670851,674458,679429,684400,687802,687802,692854,975938],#[(-19578),(-19578),(-14607),(-9555),(-6029),0,(-977),3788],#[396526,386843,390410,400392,400392,400392,403794,432826]],(-21),1072712,2^60⟩,⟨EasternCensus.owner70,true,#[#[305,203,102,183,81,(-20),(-122),(-41)],#[63741,244,142,223,183,20,(-81),0],#[325,223,203,203,163,0,(-20),15691]],(-21),4319,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-467146),(-462196),(-457246),(-452295),(-449739),(-444788),(-444707),(-435009)],#[472883,448551,453501,463199,468149,468230,473181,520166],#[(-28050),(-23100),(-12728),(-8452),(-8370),(-3420),0,8251]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[249281,26040,26040,26040,26000,25837,25837,25837],#[2528,(-30445),(-30445),(-30445),(-30486),(-30648),(-30648),0],#[2325,3874,41,41,0,0,(-163),(-203)]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-54099),(-32768),0,16384,53013,287086,30751,(-25471)],#[(-153550),(-189991),(-157223),0,(-140839),(-157223),(-189991),(-182694)]],(-21),(-164262),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-49152),0,32768,49152,66542,32768,16384,(-16384)],#[0,49152,81920,98304,98304,81920,49152,32768]],(-21),83968,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-18405),(-16093),0,0,0,0,(-24576),0],#[(-98304),(-49152),(-24576),0,58726,(-24576),(-24576),(-24576)]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-137787),(-109705),(-138114),(-113538),(-113538),(-113538),(-113538),(-138114)],#[(-11532),(-49152),0,24576,82190,0,0,0]],(-21),(-110466),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[249631,243445,253685,264789,261560,271800,261560,273207],#[(-28355),(-18115),(-28355),(-18115),(-20480),(-10240),0,(-6186)]],(-14),243445,2^60⟩,⟨EasternCensus.owner75,true,#[#[2505,8920,10240,0,(-321),9919,8962,(-1278)],#[11386,957,0,10240,9919,(-321),999,8707]],(-14),9919,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-7832),14696,(-7832),(-508),2048,4950,33826,4950],#[40106,(-27478),0,(-2048),508,7832,(-14696),7832]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[692673,715201,692673,694802,694762,692470,714998,1003701],#[(-44853),(-22325),203,(-2089),(-2129),0,(-22528),63220]],(-14),692673,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[428745,388915,400678,412605,410887,405303,396705,452452],#[(-314471),(-293991),(-302589),(-262062),(-267120),(-297963),(-286201),(-306681)]],(-14),102714,2^60⟩,⟨EasternCensus.owner77,true,#[#[31385,9221,19722,(-280),0,20480,10620,31100],#[(-10620),9860,0,30340,20760,758,11259,(-9221)]],(-14),20480,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-21170),(-21701),(-10597),1691,0,12288,0,2727],#[(-180615),(-177888),(-190176),(-177888),(-179578),0,(-156186),(-156718)]],(-14),(-177888),2^60⟩,⟨EasternCensus.owner78,true,#[#[2244,8659,20947,8659,8659,20947,12288,0],#[0,(-12288),(-20947),(-8659),(-8659),(-20947),(-8659),(-1306)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-432460),(-404103),(-432775),(-445077),(-442521),(-419993),(-391321),(-166356)],#[385177,391321,419993,442521,445077,432775,404103,432460]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[2528,14548,(-2948),(-31620),(-31661),(-9377),14345,0],#[0,(-14345),9377,31661,31620,2948,(-14548),(-2528)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[183826,17938,(-12782),(-33276),(-30720),0,30720,231109],#[(-76169),(-45449),(-14729),15991,18547,0,(-32667),(-28886)]],(-14),(-14729),2^60⟩,⟨EasternCensus.owner82,true,#[#[38407,25851,0,(-30557),(-30598),(-122),25648,35879],#[(-35879),(-25648),122,30598,30557,0,(-25851),(-38407)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-16169),(-32553),(-16169),215,0,16384,0,(-16384)],#[(-554533),(-570917),(-587301),(-570917),(-571132),(-554748),(-538364),(-554748)]],(-14),(-570917),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-147456),(-131072),(-114688),(-98304),(-19113),(-32768),0,(-897)],#[(-31871),(-16384),0,49152,65536,81920,98304,114688]],(-14),(-32768),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,141073,260618,159450,843551,187897,2048000,395825,607890,168287,3118080,159071,762163,826067,2850816,843552,843553,(-237182),1368830,843552,843549,843553,4887552,843553,607328,795357,1556773,(-228145),6974464,221583,843556,465457,353787,585034,6773760,32768,843553,448049,843568,32768,5152768,32768,987063,3385344,311132,32768,7275520,187897,843550,843550,843552,32768,4811776,531090,4963328,495613,843552,32768,8881152,32768,432343,1563990,843556],#[0,2811455,1907425,1519212,1518852,1920219,0,0,0,1529241,880157,591142,591101,880037,1525209,2876590,1922823,885821,352075,131072,131072,351955,884905,1935573,0,596336,131072,0,0,131072,596133,1542953,1547126,598892,131072,0,0,131072,598689,1544604,0,899833,362178,132679,132639,361975,899630,0,0,1560181,904783,603924,603883,904580,1568180,0,0,2900243,0,1566169,1566128,1992788,2946030,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank15,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank18,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank27,bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[4,5,8,10,20],#[],#[],#[],#[4,11,22],#[],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957652700734
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,1568⟩,⟨1,1,0⟩),(4,⟨1,1,674⟩,⟨1,1,2048⟩),(5,⟨1,1,3368⟩,⟨1,1,(-320)⟩),(7,⟨1,1,2556⟩,⟨1,1,(-40)⟩),(9,⟨1,1,3340⟩,⟨1,1,(-40)⟩),(10,⟨1,1,3340⟩,⟨1,1,(-40)⟩),(11,⟨1,1,3340⟩,⟨1,1,(-40)⟩),(13,⟨1,1,3340⟩,⟨1,1,(-40)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m61,m61,m61,m61,m61,m61,m61,m62,m61,m61,m61,m2,m61,m61,m61,m53,m61,m63,m61,m61,m61,m61,m61,m4,m61,m61,m61,m61,m61,m5,m61,m61,m61,m61,m61,m7,m61,m61,m61,m61,m61,m9,m61,m61,m55,m61,m61,m10,m61,m61,m61,m61,m61,m8,m61,m50,m61,m61,m61,m12,m61,m61,m61,m61]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 1568 #[0,(-5488),(-10976),(-16464),(-21952),(-27440),(-32928),(-38416),(-43904),(-49392),(-54880),(-60368),(-65856)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers7,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 674 #[0,(-2359),(-4718),(-7077),(-9436),(-11795),(-14154),(-16513),(-18872)]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344)]) rfl rfl rfl EasternCensus.covers11,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 3368 #[0,(-11788),(-23576),(-35364),(-47152),(-58940),(-70728),(-82516),(-94304),(-106092)]) (.straight 1 (-320) #[0,1120,2240,3360,4480,5600,6720,7840,8960,10080]) rfl rfl rfl EasternCensus.covers24,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 2556 #[0,(-8946),(-17892),(-26838),(-35784),(-44730),(-53676),(-62622)]) (.straight 1 (-40) #[0,140,280,420,560,700,840,980]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-1461669),(-1441189),(-1420709),(-1400229),(-1385313),(-1383845),(-1387941),(-1400229),(-1379749),(-1359269),(-1311585),(-1323873),(-1322405),(-1326501),(-1338789)]) (.tiny #[(-50368),(-46272),(-42176),(-38080),(-23136),(-8192),(-4096),0,4096,19040,33984,38080,42176,46272,61216]) rfl rfl rfl EasternCensus.covers42,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 3340 #[0,(-11690),(-23380),(-35070),(-46760)]) (.straight 1 (-40) #[0,140,280,420,560]) rfl rfl rfl EasternCensus.covers52,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 3340 #[0,(-11690),(-23380),(-35070),(-46760)]) (.straight 1 (-40) #[0,140,280,420,560]) rfl rfl rfl EasternCensus.covers57,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 3340 #[0,(-11690),(-23380),(-35070),(-46760),(-58450)]) (.straight 1 (-40) #[0,140,280,420,560,700]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 3340 #[0,(-11690),(-23380),(-35070),(-46760)]) (.straight 1 (-40) #[0,140,280,420,560]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[651273,651273,654880,659851,664822,668224,668224,673195,678246,681773,686825,686825,691590,696642,979726]) (.tiny #[64046,549,447,345,244,325,223,122,20,101,0,(-102),(-203),(-122),(-41)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[5737,(-18595),(-13645),(-8695),(-3745),(-1188),3762,3844,8794,18491,23442,23523,28474,38172,85157]) (.tiny #[251809,28568,(-4405),(-4405),(-4405),(-4446),(-4608),(-4608),(-4608),(-4649),(-4811),(-4811),(-4811),(-4811),25837]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart0fad79c9b9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68b1041399
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,15,23,29,34,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,4,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[2048,4096,6144,8192,6144,0,(-10240),(-16384)],#[26624,28672,30720,256683,330411,24576,14336,0]],(-6),34816,2^60⟩,⟨EasternCensus.owner35,true,#[#[20480,14336,16384,14336,45056,(-2048),0,22528],#[14336,16384,307883,447147,10240,0,2048,0]],(-14),16384,2^60⟩),(⟨EasternCensus.owner42,false,#[#[(-30037),(-15019),0,15019,30037,45056,75093,72363],#[(-17749),(-30037),(-15019),0,193195,30037,45056,57344],#[(-32768),(-17749),0,12288,32768,53248,68267,69632]],(-30),101034,2^60⟩,⟨EasternCensus.owner42,true,#[#[(-4779),(-25259),0,(-20480),(-37547),(-58027),(-32768),(-53248)],#[32768,15701,(-4779),119467,0,(-17067),(-37547),0],#[0,(-20480),(-16384),(-20480),(-32768),(-53248),(-49152),(-53248)]],(-18),(-79190),2^60⟩)),((⟨EasternCensus.owner65,false,#[#[271360,474795,394240,476843,468651,532139,492544,487083],#[477867,0,(-92843),208213,122197,329045,5461,0]],(-26),492544,2^60⟩,⟨EasternCensus.owner65,true,#[#[0,6144,36864,86016,86016,92160,98304,104448],#[(-12288),(-6144),0,6144,36864,144725,86016,92160]],(-16),98304,2^60⟩),(⟨EasternCensus.owner69,false,#[#[87381,98987,54613,62805,54613,30037,21845,0],#[62805,54613,32768,36864,0,8192,0,(-24576)]],(-14),62805,2^60⟩,⟨EasternCensus.owner69,true,#[#[32768,24576,0,8192,0,(-24576),(-49152),(-73728)],#[(-116736),(-141312),(-165888),(-157696),(-165888),(-190464),(-193877),(-223232)]],(-10),(-157696),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,0,0,0,0],#[0,0,0,20480,20480,0,0,4096]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[16384,16384,16384,16384,16384,16384,16384,16384],#[0,0,0,0,0,0,0,65536],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-16384)]],(-21),0,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-463019),(-843947),(-843947),(-843947),(-843947),(-843947),(-843947),(-843947)],#[839339,839339,839339,839339,851627,839339,839339,880299],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[1908565,1908565,1908565,1908565,1908565,1908565,1908565,1908565],#[28672,0,0,0,0,0,0,28672],#[0,0,0,0,0,0,0,0]],(-21),1913173,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-94208),(-59392),(-26624),(-10240),(-10240),245760,0,(-59392)],#[(-81920),(-32768),0,209579,16384,540672,(-32768),(-32768)]],(-21),(-40960),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-116053),(-66901),(-34133),(-17749),(-7509),(-34133),(-50517),(-83285)],#[(-217771),(-168619),(-135851),(-119467),0,(-135851),(-168619),(-185003)]],(-21),(-200704),2^60⟩),(⟨EasternCensus.owner74,false,#[#[58709,24576,49152,73728,73728,169984,0,49152],#[(-4779),0,79872,169984,161792,481280,0,24576]],(-19),76800,2^60⟩,⟨EasternCensus.owner74,true,#[#[0,51200,0,24576,24576,24576,24576,0],#[(-8192),0,0,137216,137216,0,0,0]],(-21),27648,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,2048,(-8192),2048,0,10240,0,0],#[0,0,(-10240),0,(-2048),153600,(-2048),0]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,2048,12288,2048,2048,10240,0,2048],#[(-2048),0,(-10240),(-2048),(-2048),(-12288),(-2048),0]],(-14),0,2^60⟩),(⟨EasternCensus.owner76,false,#[#[1116843,1145515,1116843,1125035,1125035,1116843,1139371,1432235],#[192512,0,22528,14336,14336,22528,0,90112]],(-14),1139371,2^60⟩,⟨EasternCensus.owner76,true,#[#[28672,6144,(-22528),(-14336),(-14336),(-22528),0,0],#[0,0,22528,14336,14336,22528,0,(-28672)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[940715,787797,787797,779605,800085,787797,808277,828757],#[(-20480),15019,20480,8192,35499,20480,20480,0]],(-14),808277,2^60⟩,⟨EasternCensus.owner77,true,#[#[54613,20480,0,5461,25941,13653,34133,54613],#[(-20480),0,20480,8192,28672,34133,13653,(-6827)]],(-14),34133,2^60⟩),(⟨EasternCensus.owner78,false,#[#[24576,12288,0,8192,0,12288,20480,24576],#[0,4096,12288,24576,16384,24576,12288,0]],(-14),24576,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-8192),(-20480),(-12288),(-24576),(-24576),(-12288),(-12288),0],#[215723,228011,228011,240299,240299,228011,236203,223915]],(-14),215723,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[348160,0,(-28672),(-45056),(-45056),(-28672),0,(-28672)],#[118784,0,28672,45056,45056,28672,0,16384]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[1079979,1096363,1067691,1051307,1051307,1067691,1096363,1079979],#[(-28672),(-45056),(-16384),0,0,(-16384),(-45056),(-28672)]],(-14),1051307,2^60⟩),(⟨EasternCensus.owner82,false,#[#[0,(-8192),(-38912),(-69632),(-69632),(-38912),(-8192),(-38912)],#[38912,8192,45056,69632,69632,38912,8192,0]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[38912,30720,0,(-30720),(-30720),0,30720,219136],#[(-38912),(-30720),0,30720,30720,0,(-30720),(-38912)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-38229),(-42325),(-58709),(-42325),2731,19115,2731,0],#[2731,0,(-16384),28672,45056,61440,45056,40960]],(-14),2731,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-115371),(-98987),(-80555),(-60075),(-34816),(-16384),0,9557],#[(-27989),(-18432),0,25259,45739,64171,80555,96939]],(-14),(-18432),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,498688,183296,2048000,391168,598016,164864,3118080,155648,1247915,812032,2850816,167936,1247915,1247914,1252694,1030144,574464,1247915,4887552,1247915,598016,782336,1378646,1247915,6974464,184320,1314817,460800,356352,2124800,6773760,32768,1247915,443392,1748992,32768,5152768,32768,979968,3385344,344064,32768,7275520,183296,1138688,422912,1247915,32768,4811776,521216,4963328,495616,409600,32768,8881152,32768,475136,1655808,1247916],#[0,2848085,1949696,0,0,1963349,0,0,0,1554432,897024,602112,602112,897024,1552384,2852864,1949696,897024,360448,131072,131072,360448,897024,1963349,1552384,602112,131072,0,0,131072,602112,1560576,1552384,602112,131072,0,0,131072,602112,1552384,0,897024,360448,131072,131072,360448,897024,0,0,1552384,897024,602112,602112,897024,1570133,0,0,2972330,0,1552384,1552384,1984511,2919082,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank18,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank27,bank28,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank30,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1 axisTuples3.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[],#[],#[],#[],#[],#[14],#[15],#[],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957669477926
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= []
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m64,m64,m64,m64,m64,m64,m64,m14,m64,m64,m64,m2,m64,m64,m64,m53,m64,m65,m64,m64,m64,m64,m64,m4,m64,m64,m64,m64,m64,m5,m64,m64,m64,m64,m16,m7,m64,m64,m64,m64,m64,m9,m64,m64,m55,m64,m64,m10,m64,m64,m64,m64,m64,m8,m64,m50,m64,m64,m64,m12,m64,m64,m64,m64]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-47786),(-60074),(-45056),(-30038),(-15019),0,15018,27307,42325,57344,72363,87381,102400,117419,129707]) (.tiny #[27989,7509,(-9558),(-30038),(-4779),(-25259),(-42326),(-62806),(-37547),(-58027),(-75094),(-95574),(-70315),(-90795),(-53248)]) rfl rfl rfl EasternCensus.covers42,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,16384,16384,(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,(-843947),(-4608),(-4608)]) (.straight 1 0 #[0,1908565,1908565,1908565]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.1 axisTuples3.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart68b1041399
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4e47970d13
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,15,23,29,34,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[(-14336),(-8192),(-2048),0,0,(-8192),(-18432),(-6144)],#[(-12288),(-6144),0,203595,277323,576331,(-16384),(-30720)]],(-6),(-12288),2^60⟩,⟨EasternCensus.owner35,true,#[#[(-35840),(-29696),(-27648),(-29696),(-31744),(-37888),(-35840),(-35840)],#[0,0,287563,426827,(-6144),(-8192),(-2048),0]],(-14),(-35840),2^60⟩),(⟨EasternCensus.owner47,false,(Array.replicate 4 #[20237,14455,8673,2891,(-2891),(-8673),(-14455),(-20237)]),(-30),(-7468),2^60⟩,⟨EasternCensus.owner47,true,(Array.replicate 4 #[10122,7230,4338,1446,(-1446),(-4338),(-7230),(-10122)]),(-26),2892,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-185344),(-234496),(-199680),(-240640),(-240640),(-222208),(-216064),(-209920)],#[(-417310),(-349726),122880,(-251422),0,219136,(-196126),(-189982)]],(-26),(-406046),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-227328),(-196608),(-153600),(-30720),(-55296),(-24576),(-6144),0],#[(-834560),(-828416),(-437730),(-730112),(-656866),(-656384),(-625664),(-404480)]],(-16),(-828416),2^60⟩),(⟨EasternCensus.owner69,false,#[#[(-32768),(-8192),0,(-5542),(-6264),(-14456),(-39032),(-63608)],#[8192,0,(-24576),(-49152),(-49875),(-55416),(-30840),(-22648)]],(-14),(-55417),2^60⟩,⟨EasternCensus.owner69,true,#[#[52284,24576,0,(-40960),(-49152),(-73728),(-98304),(-109387)],#[81920,57344,32768,24576,0,(-40960),(-65536),(-93244)]],(-10),(-8192),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[0,(-53248),(-53248),(-53248),(-53248),(-53248),(-53248),0],#[12288,0,0,0,0,0,0,12288]],(-21),(-49152),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[53248,0,0,0,0,0,0,53248],#[12288,0,0,0,0,0,0,12288]],(-21),4096,2^60⟩),(⟨EasternCensus.owner72,false,#[#[28672,28672,28672,28672,28672,28672,28672,28672],#[0,(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[(-61440),(-61440),(-61440),(-61440),(-61440),(-61440),(-61440),(-61440)]],(-21),(-56832),2^60⟩,⟨EasternCensus.owner72,true,#[#[234496,234496,234496,234496,234496,234496,234496,234496],#[0,(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[0,0,12288,0,0,0,0,0]],(-21),210432,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-942080),(-892928),(-860160),(-843776),(-798720),(-557056),(-892928),(-875339)],#[(-81920),(-32768),0,204077,209860,599462,199740,(-15179)]],(-21),(-856907),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-126735),(-77583),0,(-28431),(-5301),(-32768),(-49152),(-81920)],#[(-1531904),(-1482752),(-1449984),(-1256267),(-1253376),(-1449984),(-1482752),(-1487089)]],(-21),(-1513472),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-73728),(-9879),0,0,(-24576),149865,(-59031),(-34455)],#[(-73728),(-24576),0,90112,24576,0,(-9879),(-34455)]],(-19),(-31383),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-147456),(-73728),(-24576),0,0,0,(-24576),(-49152)],#[24576,0,49152,149143,73728,49152,24576,24576]],(-21),27648,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,0,(-10240),0,0,36864,0,0],#[(-167936),(-167936),(-178176),(-167936),(-167936),0,(-167936),(-167936)]],(-14),(-167936),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-138240),(-138240),(-128000),(-138240),(-138240),(-128000),(-138240),(-138240)],#[0,0,(-10240),0,0,(-10240),0,0]],(-14),(-138240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,(-274432),(-303104),(-294912),(-294912),(-303104),(-280576),(-303104)],#[0,(-77824),(-55296),(-63488),(-63488),(-55296),(-77824),0]],(-14),(-358400),2^60⟩,⟨EasternCensus.owner76,true,#[#[899072,624640,595968,604160,604160,595968,624640,595968],#[22528,0,22528,14336,14336,22528,0,0]],(-14),618496,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[12288,(-8192),(-28672),(-20480),(-20480),0,0,40960],#[(-724992),(-704512),(-704512),(-675840),(-675840),(-487424),(-696320),(-716800)]],(-14),(-704512),2^60⟩,⟨EasternCensus.owner77,true,#[#[61440,20480,0,0,0,20480,20480,61440],#[0,20480,20480,40960,40960,40960,20480,0]],(-14),40960,2^60⟩),(⟨EasternCensus.owner78,false,#[#[12288,0,(-12288),0,0,12288,0,12288],#[0,12288,0,12288,12288,188416,12288,0]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,0,40960,(-12288),(-12288),0,0,0],#[0,0,0,12288,12288,0,0,0]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[40960,45056,28672,0,0,16384,45056,40960],#[(-40960),(-45056),(-16384),0,0,(-28672),(-45056),(-40960)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[245760,249856,221184,204800,204800,221184,249856,450560],#[40960,36864,65536,81920,81920,65536,36864,40960]],(-14),286720,2^60⟩),(⟨EasternCensus.owner82,false,#[#[307200,286720,268288,243712,243712,268288,286720,462848],#[0,20480,38912,63488,63488,38912,20480,0]],(-14),307200,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-20480),(-38912),(-63488),(-63488),(-32768),(-20480),0],#[0,20480,32768,63488,63488,38912,20480,0]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[16384,0,(-49152),0,49152,339968,104087,87703],#[(-124085),(-140469),(-101918),(-52766),(-3614),12770,0,(-52766)]],(-14),(-36382),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-983040),(-966656),(-950272),(-899433),(-833897),(-833897),(-817513),(-801129)],#[(-149143),(-132759),(-116375),(-43851),(-16384),0,16384,46261]],(-14),(-950272),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,446464,183296,515135,391168,610304,164864,3118080,155648,453093,832512,2850816,155648,1192786,446464,446466,934249,446464,446464,4887552,446464,610304,782218,446464,446464,6974464,446464,446468,460800,303104,2124800,6773760,32768,351232,443392,446468,32768,5152768,32768,826368,3385344,266240,32768,7275520,183296,446464,443392,1032192,32768,4811776,533504,4963328,446464,446464,32768,8881152,32768,520192,1621000,1213624],#[0,2865991,1937408,0,1540096,1971374,0,0,0,1554550,897024,602112,602112,897024,1540096,2887672,1937408,897024,360448,131072,131072,360448,897024,1937408,1540096,602112,131072,0,0,131072,602112,1540096,1540096,602112,131072,0,0,131072,602112,1540096,0,897024,360448,131072,131072,360448,897024,0,0,1540096,897024,602112,602112,897024,1551899,0,0,2892258,0,1540096,1540096,1971379,2877799,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank18,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank27,bank28,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank30,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1 axisTuples3.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[14],#[15],#[],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073692774375,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957669477942
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-5782)⟩,⟨1,1,(-2892)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=7 → s≠3 ∧ s≠4 ∧ s≠24) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked7:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠24 → chart.extra 7 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠7 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h7
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq7) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m59,m59,m59,m59,m59,m59,m59,m66,m59,m59,m59,m2,m59,m59,m59,m53,m59,m60,m59,m59,m59,m59,m59,m4,m59,m59,m59,m59,m59,m5,m59,m59,m59,m59,m16,m7,m59,m59,m59,m59,m59,m9,m59,m59,m55,m59,m59,m10,m59,m59,m59,m59,m59,m8,m59,m50,m59,m59,m59,m12,m59,m59,m59,m59]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-5782) #[0,20237,40474,60711,80948]) (.straight 1 (-2892) #[0,10122,20244,30366,40488]) rfl rfl rfl EasternCensus.covers47,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,0,(-53248),(-53248)]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,28672,0,(-61440)]) (.straight 1 0 #[0,234496,205824,205824]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.1 axisTuples3.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart4e47970d13
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf11f56e189
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,15,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,22,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[(-6144),0,6144,8192,6144,0,(-10240),(-24576)],#[4096,10240,16384,18432,16384,10240,0,(-14336)]],(-6),12288,2^60⟩,⟨EasternCensus.owner35,true,#[#[4974,0,2048,0,19310,6144,(-6144),(-8192)],#[0,(-2048),(-4096),(-10240),(-8192),(-10240),(-8192),24576]],(-14),(-8192),2^60⟩),(⟨EasternCensus.owner47,false,(Array.replicate 4 #[4095,2925,1755,585,(-585),(-1755),(-2925),(-4095)]),(-30),(-1170),2^60⟩,⟨EasternCensus.owner47,true,(Array.replicate 4 #[4095,2925,1755,585,(-585),(-1755),(-2925),(-4095)]),(-26),1170,2^60⟩)),((⟨EasternCensus.owner49,false,#[#[143872,199168,184539,209115,225207,708242,159963,184539],#[65243,(-24576),0,16091,108251,56759,81335,(-8485)],#[(-173787),(-157696),(-133120),(-120832),(-120832),(-133120),0,(-194560)]],(-9),0,2^60⟩,⟨EasternCensus.owner49,true,#[#[80457,18432,16384,14336,12288,0,24576,12288],#[(-61440),(-73728),(-75776),0,(-12288),337920,0,(-2048)],#[(-82798),(-58222),(-45934),(-45934),(-33646),0,(-35694),(-47982)]],(-23),(-107886),2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[(-10920),(-7800),(-4680),(-1560),1560,4680,7800,10920]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[21847,15605,9363,3121,(-3121),(-9363),(-15605),(-21847)]),(-28),(-2146),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner65,false,#[#[(-108544),(-268288),(-212992),(-139264),(-139264),(-120832),(-114688),(-108544)],#[(-545938),(-107666),(-226450),(-263314),(-349330),0,(-324754),(-318610)]],(-26),(-433298),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-12288),6144,12288,6144,6144,0,18432,36864],#[135168,0,18432,24576,18432,18432,12288,565248]],(-16),24576,2^60⟩),(⟨EasternCensus.owner69,false,#[#[8192,0,24576,113810,131365,403749,105911,112933],#[(-7022),0,7607,48567,73143,97719,105911,97719]],(-14),105911,2^60⟩,⟨EasternCensus.owner69,true,#[#[0,(-24576),(-49152),26624,(-50907),(-75483),(-100059),(-109714)],#[0,(-24576),(-49152),(-42715),(-50907),(-75483),(-100059),(-90990)]],(-10),(-91867),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-90405),(-90405),(-90405),(-90405),(-90405),(-90405),(-78117),(-90405)],#[(-64366),(-64366),(-64366),(-64366),(-64366),(-64366),(-64366),0],#[153600,150674,150674,150674,150674,150674,150674,153600]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[(-265216),(-265216),(-265216),(-265216),(-265216),(-265216),(-265216),(-265216)],#[345966,281600,281600,281600,281600,281600,281600,345966],#[2926,(-20480),(-20480),0,0,(-20480),(-20480),2926]],(-21),0,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-39790),(-39790),(-39790),(-39790),(-39790),(-39790),(-39790),(-39790)],#[39790,0,0,0,0,0,0,39790],#[0,0,0,0,0,0,0,0]],(-21),(-35182),2^60⟩,⟨EasternCensus.owner72,true,#[#[(-169618),(-169618),(-169618),(-169618),(-169618),(-169618),(-169618),(-169618)],#[204800,165010,165010,165010,165010,165010,165010,204800],#[0,0,0,0,0,1170,0,0]],(-21),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[(-810082),(-777314),(-744546),(-688567),(-691688),(-744546),(-777314),(-813592)],#[(-49152),0,32768,235422,233472,32768,0,(-36279)]],(-21),(-762393),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-74118),(-24966),7802,57149,24186,16384,0,(-32768)],#[0,49152,81920,286135,293547,81920,49152,41350]],(-21),67584,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-24576),0,24576,24576,28672,0,(-24576),(-24576)],#[(-13458),(-24576),0,0,0,(-24576),(-49152),(-49152)]],(-19),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-412672),(-433152),(-384000),(-359424),(-359424),(-355328),(-384000),(-412672)],#[(-147456),(-36864),(-24576),0,0,(-24576),(-53248),(-53248)]],(-21),(-409600),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[10240,0,(-10240),0,0,25746,0,10240],#[(-10240),0,(-10240),0,0,156818,0,(-10240)]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,0,(-10240),(-10240),(-10240),0,0,0],#[(-10240),(-10240),(-10240),0,0,0,(-10240),(-10240)]],(-14),(-10240),2^60⟩),(⟨EasternCensus.owner76,false,#[#[314222,28672,0,8192,8192,0,22528,0],#[0,(-22528),0,(-8192),(-8192),0,(-22528),66414]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[291694,6144,(-22528),(-14336),(-14336),(-22528),6144,291694],#[88942,0,22528,14336,14336,22528,0,88942]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[35889,20480,0,(-14824),(-14824),(-11118),20480,60075],#[(-585192),(-543061),(-533114),(-526287),(-529408),(-544232),(-564712),(-580120)]],(-14),(-544232),2^60⟩,⟨EasternCensus.owner77,true,#[#[74898,28477,7997,0,0,7997,39595,74898],#[(-31598),0,20480,28477,34718,20480,0,(-6632)]],(-14),28477,2^60⟩),(⟨EasternCensus.owner78,false,#[#[24576,12288,0,12288,12288,24576,12288,24576],#[(-12288),0,(-12288),0,0,165010,0,(-12288)]],(-14),12288,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,0,0,(-12288),(-12288),0,0,0],#[0,0,0,12288,12288,0,0,0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[211822,0,(-12288),(-28672),(-28672),(-12288),0,(-15214)],#[2926,(-12288),0,16384,16384,0,(-12288),2926]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner81,true,#[#[390437,405650,393362,376978,376978,393362,405650,390437],#[162816,147602,159890,176274,176274,159890,147602,162816]],(-14),553252,2^60⟩),(⟨EasternCensus.owner82,false,#[#[0,(-9362),(-33938),(-64658),(-64658),(-40082),(-9362),177883],#[(-21358),9362,40082,64658,64658,33938,9362,0]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-9362),(-40082),(-64658),(-64658),(-33938),(-9362),0],#[(-9362),0,24576,55296,55296,30720,0,(-9362)]],(-14),(-9362),2^60⟩)))
def axisTuples4:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[78117,61733,45349,0,(-16384),0,(-16384),(-32768)],#[32768,16384,0,23406,0,245467,(-61733),(-78117)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-860891),(-863232),(-846848),(-860014),(-810862),(-794478),(-778094),(-761710)],#[(-819054),(-802670),(-786286),(-737134),(-720750),(-733915),(-717531),(-719872)]],(-14),(-1580764),2^60⟩)
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,484352,183296,500296,1288192,622593,164864,3118080,155648,573589,821394,2850816,(-199973),1351316,(-26112),573589,573586,573586,131072,4887552,454461,611474,684911,1136597,573586,6974464,149212,573588,460800,573586,573586,6773760,32768,573586,443392,1985979,32768,5152768,32768,972946,3385344,321536,32768,7275520,183296,573590,573586,1008786,32768,4811776,522386,4963328,496786,573586,32768,8881152,32768,500882,1350951,573588],#[0,2875390,1948526,1551214,1551214,1971052,0,0,0,1553554,897024,602112,602112,897024,1551214,2874220,1967249,897024,360448,131072,131072,360448,0,1948526,1551214,602112,131072,0,0,131072,602112,1551214,1551214,602112,131072,0,0,131072,602112,1551214,0,897024,360448,131072,131072,360448,897024,0,0,1551214,897024,602112,602112,897024,1557355,0,0,2901913,0,1551214,1551214,1956718,2864860,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank18,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank27,bank28,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank30,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1 axisTuples4.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[10],#[],#[],#[],#[14],#[15],#[],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,10,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073692774391,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551607,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957665283646
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-1170)⟩,⟨1,1,(-1170)⟩),(10,⟨1,1,3120⟩,⟨1,1,(-6242)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=7 → s≠3 ∧ s≠24) → (i=34 → s≠3) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked7:∀s:Cell,s≠3 ∧ s≠24 → chart.extra 7 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠7 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h7 h34
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq7 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m67,m67,m67,m67,m67,m67,m67,m68,m69,m67,m67,m2,m67,m67,m67,m53,m67,m70,m67,m67,m67,m67,m67,m4,m67,m67,m67,m67,m67,m5,m67,m67,m67,m67,m71,m7,m67,m67,m67,m67,m67,m9,m67,m67,m55,m67,m67,m10,m67,m67,m67,m67,m67,m8,m67,m50,m67,m67,m67,m12,m67,m67,m67,m67]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-1170) #[0,4095,8190,12285,16380]) (.straight 1 (-1170) #[0,4095,8190,12285,16380]) rfl rfl rfl EasternCensus.covers47,
PrefixBooks.axes 9 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[209115,119296,143872,159963,184539,200630,225206,135387,159963,176054,200630,216722,241298,151478,176054]) (.tiny #[19017,(-43008),(-55296),(-57344),(-59392),(-61440),(-73728),(-75776),(-61440),(-63488),12288,0,(-2048),12288,10240]) rfl rfl rfl EasternCensus.covers49,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3120 #[0,(-10920),(-21840),(-32760),(-43680)]) (.straight 1 (-6242) #[0,21847,43694,65541,87388]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-90405),(-154771),(-4097)]) (.straight 1 0 #[0,(-265216),16384,(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-39790),(-39790),(-39790)]) (.straight 1 0 #[0,(-169618),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.1 axisTuples4.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartf11f56e189
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte4da148008
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,15,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,4,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[887808,873472,879616,881664,881664,873472,863232,887808],#[24576,30720,141312,251904,325632,614400,0,(-14336)]],(-6),906240,2^60⟩,⟨EasternCensus.owner35,true,#[#[4096,(-2048),0,(-2048),(-2048),(-4096),(-10240),(-12288)],#[10240,8192,296960,0,436224,(-2048),0,10240]],(-14),(-2048),2^60⟩),(⟨EasternCensus.owner42,false,#[#[(-28672),0,36864,73728,110592,139264,151552,163840],#[(-167936),(-139264),(-102400),(-65536),(-28672),0,12288,24576],#[(-192512),(-163840),(-126976),(-90112),(-61440),237568,18432,0]],(-30),0,2^60⟩,⟨EasternCensus.owner42,true,#[#[24576,4096,0,(-2048),(-22528),(-53248),(-57344),(-59392)],#[40960,20480,0,(-2048),(-6144),(-36864),(-57344),(-59392)],#[0,(-20480),(-40960),(-45056),(-57344),(-77824),(-98304),(-102400)]],(-18),(-94208),2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-227328),(-159744),(-104448),(-30720),(-30720),(-12288),(-6144),0],#[354304,(-276480),(-221184),(-178176),0,(-129024),(-122880),(-116736)]],(-26),(-122880),2^60⟩,⟨EasternCensus.owner65,true,#[#[521216,576512,744448,680960,668672,687104,705536,711680],#[0,6144,24576,43008,104448,141312,172032,190464]],(-16),717824,2^60⟩),(⟨EasternCensus.owner69,false,#[#[40960,32768,24576,32768,24576,274432,34816,0],#[32768,24576,0,8192,0,8192,0,(-8192)]],(-14),32768,2^60⟩,⟨EasternCensus.owner69,true,#[#[149504,141312,116736,92160,63488,24576,0,(-24576)],#[49152,24576,0,(-38912),(-67584),(-92160),(-100352),(-124928)]],(-10),57344,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[1200128,1200128,1200128,1200128,1200128,1200128,1200128,1200128],#[0,0,0,0,0,0,0,65536],#[0,0,0,20480,20480,0,0,24576]],(-21),1204224,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[65536,0,0,0,0,0,0,65536],#[916480,912384,912384,912384,912384,912384,912384,916480]],(-21),916480,2^60⟩),(⟨EasternCensus.owner72,false,#[#[1172480,1172480,1172480,1172480,1172480,1172480,1172480,1397760],#[28672,0,0,12288,12288,0,0,28672],#[860160,860160,860160,860160,860160,860160,860160,860160]],(-21),2037248,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[28672,0,0,12288,0,0,0,28672],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-81920),(-32768),0,16384,16384,0,(-32768),(-65536)],#[(-49152),0,32768,49152,86016,32768,0,(-32768)]],(-21),(-14336),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-108544),(-43008),61440,38912,106496,55296,38912,6144],#[61440,0,249856,169984,49152,32768,0,65536]],(-21),57344,2^60⟩),(⟨EasternCensus.owner74,false,#[#[311296,360448,385024,473088,473088,399360,374784,399360],#[(-73728),(-24576),0,129024,129024,0,129024,14336]],(-19),402432,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-73728),(-73728),83968,0,0,36864,38912,(-73728)],#[(-267264),(-267264),(-218112),(-193536),(-193536),(-218112),(-267264),(-267264)]],(-21),(-264192),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[10240,0,(-10240),0,0,10240,10240,10240],#[(-10240),(-10240),(-10240),0,0,10240,0,(-10240)]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[10240,0,(-10240),0,0,10240,10240,10240],#[0,0,0,10240,10240,20480,10240,0]],(-14),10240,2^60⟩),(⟨EasternCensus.owner76,false,#[#[1517568,1224704,1202176,1210368,1210368,1202176,1224704,1202176],#[1034240,1011712,1034240,1026048,1026048,1034240,1011712,1101824]],(-14),2236416,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,28672,0,8192,8192,0,22528,0],#[90112,0,22528,14336,14336,22528,0,90112]],(-14),22528,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[40960,12288,(-8192),0,20480,20480,20480,40960],#[(-20480),0,0,0,20480,28672,8192,(-12288)]],(-14),20480,2^60⟩,⟨EasternCensus.owner77,true,#[#[942080,901120,909312,921600,888832,909312,909312,942080],#[(-40960),(-20480),(-20480),0,0,(-20480),(-12288),(-32768)]],(-14),888832,2^60⟩),(⟨EasternCensus.owner78,false,#[#[770048,757760,745472,757760,757760,790528,770048,770048],#[348160,348160,348160,360448,360448,512000,360448,348160]],(-14),1118208,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,(-12288),0,(-12288),(-12288),0,0,0],#[(-12288),(-12288),(-12288),0,0,(-12288),0,(-12288)]],(-14),(-12288),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[1417216,1204224,1175552,1159168,1159168,1175552,1204224,1187840],#[16384,0,28672,45056,45056,28672,0,16384]],(-14),1204224,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-16384),0,(-28672),(-45056),(-45056),(-28672),0,(-16384)],#[(-12288),(-28672),0,16384,16384,0,(-28672),(-12288)]],(-14),(-28672),2^60⟩),(⟨EasternCensus.owner82,false,#[#[8192,0,(-30720),(-61440),(-61440),(-30720),0,188416],#[(-8192),0,30720,61440,61440,36864,0,(-8192)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1202176,1193984,1173504,1132544,1132544,1173504,1193984,1202176],#[0,8192,38912,69632,69632,38912,8192,0]],(-14),1202176,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[22528,6144,(-14336),2048,(-69632),(-53248),(-69632),(-98304)],#[98304,81920,53248,73728,53248,14336,(-2048),(-22528)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-241664),(-221184),(-196608),(-114688),(-65536),(-16384),0,16384],#[0,16384,65536,147456,196608,221184,241664,258048]],(-14),16384,2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,1355776,183296,2048000,391168,598016,164864,3118080,155648,1355776,820224,2850816,1355776,1239040,1355776,1374208,1355776,582656,1355776,4887552,1355776,1355776,784384,1268736,1355776,6974464,1355776,1355776,460800,356352,572416,6773760,32768,408576,443392,1884160,32768,5152768,32768,982016,3385344,1355776,32768,7275520,183296,1097728,1355776,1355776,32768,4811776,521216,4963328,1355776,425984,32768,8881152,32768,505856,1355776,1355776],#[0,2846720,1949696,1552384,0,1968128,0,0,0,1552384,897024,602112,602112,897024,1552384,2861056,1949696,897024,360448,131072,131072,360448,897024,1957888,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,0,897024,360448,131072,131072,360448,897024,0,0,1552384,897024,602112,602112,897024,1570816,0,0,2977792,0,1552384,1552384,1990656,2899968,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank18,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank27,bank28,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank30,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1 axisTuples3.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[],#[],#[],#[],#[],#[14],#[15],#[],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073705357311,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551607,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957669477934
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= []
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=34 → s≠3) → (i=8 → s≠22) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 → chart.extra 34 s=true:=by decide +kernel
 have blocked8:∀s:Cell,s≠22 → chart.extra 8 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠34 → i≠8 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h34 h8
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq8:i=8
 · subst i; exact blocked8 s (h8 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq34 eq8) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m72,m72,m72,m72,m72,m72,m72,m14,m73,m72,m72,m2,m72,m72,m72,m53,m72,m74,m72,m72,m72,m72,m72,m4,m72,m72,m72,m72,m72,m5,m72,m72,m72,m72,m64,m7,m72,m72,m72,m72,m72,m9,m72,m72,m55,m72,m72,m10,m72,m72,m72,m72,m72,m8,m72,m50,m72,m72,m72,m12,m72,m72,m72,m72]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[(-196608),(-167936),(-139264),(-102400),(-65536),(-28672),(-16384),(-4096),24576,61440,98304,135168,163840,176128,188416]) (.tiny #[65536,45056,24576,4096,0,(-12288),(-32768),(-53248),(-57344),(-59392),(-90112),(-110592),(-114688),(-116736),(-118784)]) rfl rfl rfl EasternCensus.covers42,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,1200128,1200128,1200128]) (.straight 1 0 #[0,0,0,912384]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,1172480,1172480,2032640]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.1 axisTuples3.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharte4da148008
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcba034812d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,15,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,58,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner35,false,#[#[(-6144),0,6144,8192,6144,0,(-10240),(-24576)],#[(-280576),(-274432),(-268288),(-266240),0,(-274432),94208,235520]],(-6),(-272384),2^60⟩,⟨EasternCensus.owner35,true,#[#[0,6144,12288,14336,14336,12288,6144,0],#[14336,12288,292864,0,0,6144,12288,14336]],(-14),14336,2^60⟩),(⟨EasternCensus.owner47,false,(Array.replicate 4 #[20237,14455,8673,2891,(-2891),(-8673),(-14455),(-20237)]),(-30),(-7468),2^60⟩,⟨EasternCensus.owner47,true,(Array.replicate 4 #[10122,7230,4338,1446,(-1446),(-4338),(-7230),(-10122)]),(-26),2892,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[0,(-147456),22528,(-49152),(-18432),57344,6144,0],#[(-533504),(-465920),(-72704),(-367616),(-336896),(-318464),(-312320),(-318464)]],(-26),(-312320),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-43008),(-24576),(-6144),0,6144,0,18432,24576],#[0,6144,24576,49152,24576,30720,49152,67584]],(-16),30720,2^60⟩),(⟨EasternCensus.owner69,false,#[#[(-8192),(-16384),(-24576),0,8192,0,(-24576),(-16384)],#[0,8192,0,(-24576),0,8192,0,(-8192)]],(-14),(-16384),2^60⟩,⟨EasternCensus.owner69,true,#[#[24576,0,(-24576),(-32768),(-57344),(-87221),(-111797),(-136373)],#[79029,54453,29877,0,(-8192),(-32768),(-57344),(-81920)]],(-10),(-24576),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-733184),(-733184),(-733184),(-733184),(-733184),(-733184),(-733184),(-733184)],#[782336,729088,729088,729088,729088,729088,729088,782336],#[12288,0,0,12288,12288,0,0,12288]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[1662976,1662976,1662976,1662976,1662976,1662976,1662976,1662976],#[53248,0,0,0,0,0,0,0],#[642048,642048,642048,642048,642048,642048,642048,642048]],(-21),2309120,2^60⟩),(⟨EasternCensus.owner72,false,#[#[139264,139264,139264,139264,139264,139264,139264,139264],#[0,(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[577536,577536,577536,577536,577536,577536,577536,577536]],(-21),692736,2^60⟩,⟨EasternCensus.owner72,true,#[#[762880,762880,762880,762880,762880,762880,762880,791552],#[0,(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[0,0,12288,0,0,12288,0,0]],(-21),738816,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-109869),0,(-27949),723,33491,275155,723,(-32045)],#[(-876544),(-827392),(-794624),(-661865),(-656083),(-195162),(-827392),(-798720)]],(-21),(-808237),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-65536),(-49152),(-16384),0,0,(-16384),(-32768),(-65536)],#[(-2409),(-49152),(-16384),166249,0,(-16384),(-49152),(-65536)]],(-21),(-63488),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-49152),6144,24576,24576,0,24576,24576,6024],#[(-564826),(-515674),(-491098),(-400986),(-509651),(-64392),(-485075),(-509651)]],(-19),(-482003),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-36744),92160,86136,110712,110712,110712,110592,86016],#[(-19878),(-73728),(-24576),0,0,(-24576),(-24696),(-24696)]],(-21),89088,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,(-10240),0,(-10240),(-10240),26624,(-10240),0],#[80896,91136,80896,91136,91136,80896,91136,80896]],(-14),80896,2^60⟩,⟨EasternCensus.owner75,true,#[#[510976,510976,510976,500736,500736,510976,510976,510976],#[0,0,0,10240,10240,0,0,0]],(-14),510976,2^60⟩),(⟨EasternCensus.owner76,false,#[#[280576,6144,(-22528),(-14336),(-14336),(-22528),6144,280576],#[0,0,22528,14336,14336,22528,0,(-28672)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[954368,976896,954368,962560,962560,954368,976896,954368],#[77824,0,22528,14336,14336,22528,0,77824]],(-14),976896,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[32768,(-16384),(-36864),(-40960),(-40960),(-20480),0,32768],#[(-57344),(-36864),(-16384),4096,12288,0,(-20480),(-40960)]],(-14),(-36864),2^60⟩,⟨EasternCensus.owner77,true,#[#[73728,32768,(-16384),0,0,12288,32768,73728],#[(-49152),(-28672),(-8192),4096,4096,20480,0,(-49152)]],(-14),4096,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,0,(-12288),0,0,12288,0,0],#[0,0,(-12288),0,0,176128,0,0]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[0,0,(-12288),0,0,12288,0,0],#[65536,65536,53248,65536,65536,77824,65536,65536]],(-14),65536,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[1335296,1134592,1105920,1089536,1089536,1122304,1134592,1130496],#[0,(-4096),24576,40960,40960,24576,(-4096),0]],(-14),1130496,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-204800),(-200704),(-229376),(-245760),(-245760),(-229376),(-200704),0],#[638976,634880,663552,679936,679936,663552,634880,638976]],(-14),434176,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-618496),(-649216),(-667648),(-692224),(-692224),(-661504),(-649216),(-473088)],#[628736,649216,661504,692224,692224,667648,649216,618496]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[63488,43008,24576,0,0,24576,43008,219136],#[(-63488),(-43008),(-24576),0,0,(-24576),(-43008),(-63488)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-164201),(-147817),(-158419),(-115772),(-118182),160467,(-118182),(-113483)],#[(-4698),0,(-16384),76499,23853,40237,29636,46020]],(-14),(-118182),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-163479),(-147095),(-130711),(-81920),(-32768),(-16384),0,17709],#[(-385626),(-369242),(-352858),(-303706),(-249615),(-238532),(-222148),(-205764)]],(-14),(-369243),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,490496,183296,515135,391168,610304,164864,3118080,155648,693249,832512,2850816,1085440,929797,1085440,1295060,1085441,1085440,1085440,4887552,438272,610304,782218,1141458,1085440,6974464,(-425984),1085442,460800,1085440,584704,6773760,32768,351232,443392,1085443,32768,5152768,32768,1085440,3385344,344064,32768,7275520,183296,1085441,1085440,1085441,32768,4811776,533504,4963328,1085440,1085440,32768,8881152,32768,1085440,1085442,1085443],#[0,2865993,1937407,1540096,1540096,1980411,0,0,0,1554550,897024,602112,602112,897024,1540096,2882860,1937407,897024,360448,131072,131072,360448,897024,1937407,1540096,602112,131072,0,0,131072,602112,1540096,1540096,602112,131072,0,0,131072,602112,1540096,0,897024,360448,131072,131072,360448,897024,0,0,1540096,897024,602112,602112,897024,1558527,0,0,2903342,0,1540096,1540096,1982463,2888883,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank18,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank27,bank28,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank30,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1 axisTuples3.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[14],#[15],#[],#[17],#[6,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073692774375,18446744073705357311,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551607,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8826631957669477950
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-5782)⟩,⟨1,1,(-2892)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=7 → s≠3 ∧ s≠4 ∧ s≠24) → (i=34 → s≠3) → (i=8 → s≠22) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked7:∀s:Cell,s≠3 ∧ s≠4 ∧ s≠24 → chart.extra 7 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 → chart.extra 34 s=true:=by decide +kernel
 have blocked8:∀s:Cell,s≠22 → chart.extra 8 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠7 → i≠34 → i≠8 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h7 h34 h8
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq8:i=8
 · subst i; exact blocked8 s (h8 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq7 eq34 eq8) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m75,m75,m75,m75,m75,m75,m75,m66,m67,m75,m75,m2,m75,m75,m75,m53,m75,m76,m75,m75,m75,m75,m75,m4,m75,m75,m75,m75,m75,m5,m75,m75,m75,m75,m59,m7,m75,m75,m75,m75,m75,m9,m75,m75,m55,m75,m75,m10,m75,m75,m75,m75,m75,m8,m75,m50,m75,m75,m75,m12,m75,m75,m75,m75]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-5782) #[0,20237,40474,60711,80948]) (.straight 1 (-2892) #[0,10122,20244,30366,40488]) rfl rfl rfl EasternCensus.covers47,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers69,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,(-733184),(-4096),(-4096)]) (.straight 1 0 #[0,1662976,1662976,2305024]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 0 #[0,139264,110592,688128]) (.straight 1 0 #[0,762880,734208,734208]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples3.2.1 axisTuples3.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartcba034812d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte414f51283
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,40,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner13,false,(Array.replicate 10 #[6342,4530,2718,906,(-906),(-2718),(-4530),(-6342)]),(-76),(-5436),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-10052),(-7180),(-4308),(-1436),1436,4308,7180,10052]),(-72),2048,2^60⟩),(⟨EasternCensus.owner24,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-60),0,2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[2891,2065,1239,413,(-413),(-1239),(-2065),(-2891)]),(-70),(-2891),2^60⟩)),((⟨EasternCensus.owner35,false,#[#[0,(-8588),(-4092),(-2044),(-1382),(-10236),(-8588),0],#[(-887695),(-883200),(-881152),(-658445),(-889344),(-300715),(-908172),(-922508)]],(-6),(-889740),2^60⟩,⟨EasternCensus.owner35,true,#[#[2048,0,2048,0,(-6144),(-4496),(-2448),(-1096)],#[(-1351),0,287573,3696,1648,(-4496),0,(-4496)]],(-14),(-2448),2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-6342),(-4530),(-2718),(-906),906,2718,4530,6342]),(-44),8154,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[12943,9245,5547,1849,(-1849),(-5547),(-9245),(-12943)]),(-30),9245,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner57,false,(Array.replicate 4 #[1890,1350,810,270,(-270),(-810),(-1350),(-1890)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[2520,1800,1080,360,(-360),(-1080),(-1800),(-2520)]),(-28),0,2^60⟩),(⟨EasternCensus.owner65,false,#[#[0,(-146630),(-91334),(-15253),(-17606),50013,6970,826],#[658232,(-55296),0,43008,312033,516996,98304,92160]],(-26),99130,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-437768),(-419336),(-413192),(-407048),(-361561),(-357896),(-351752),(-345608)],#[(-1253251),(-1247107),(-1240963),(-1112763),(-1054195),(-1185667),(-1179523),(-848233)]],(-16),(-1592715),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[65505,(-49152),(-24576),0,24576,49152,73728,95430],#[(-147456),(-122880),(-98304),(-73728),(-49152),279692,0,21702],#[(-1187072),(-1162496),(-1137920),(-1035360),(-1088768),(-1064192),(-1039616),(-1017914)]],(-28),(-1083450),2^60⟩,⟨EasternCensus.owner68,true,#[#[81920,57344,49152,24576,25402,8192,0,(-24576)],#[131072,106496,98304,90112,81920,57344,49152,24576],#[106496,81920,73728,65536,103529,32768,24576,0]],(-14),196608,2^60⟩),(⟨EasternCensus.owner70,false,#[#[102776,102776,102776,102776,102776,102776,102776,102776],#[83844,20787,20787,20787,20787,20787,20787,84670],#[(-105561),(-127659),(-127659),(-125306),(-127659),(-127659),(-127659),(-105561)]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[57309,57309,57309,57309,57309,57309,57309,57309],#[(-61405),(-61405),(-61405),(-61405),(-61405),(-61405),(-61405),0],#[23590,0,0,826,0,0,0,20445]],(-21),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,12288,0,0,0],#[826,0,2353,2353,0,0,0,826]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[133263,132437,132437,132437,132437,131611,131611,130785],#[29498,0,0,0,12288,(-826),0,(-1652)],#[2318,826,826,826,0,0,(-826),(-826)]],(-21),136219,2^60⟩),(⟨EasternCensus.owner73,false,#[#[0,38487,71255,87639,87639,372469,38487,16471],#[(-49152),0,32768,49152,255186,32768,10752,(-22016)]],(-21),67671,2^60⟩,⟨EasternCensus.owner73,true,#[#[(-1174727),(-1125575),(-1092807),(-1008308),(-1010459),(-1092807),(-1109191),(-1141959)],#[(-304578),(-255426),(-222658),0,(-206274),(-134093),(-255426),(-271810)]],(-21),(-1346185),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-707456),(-644813),(-633728),(-611103),(-611644),(-498258),(-636220),(-685372)],#[(-52470),(-24576),0,0,(-24576),(-73728),116263,(-51644)]],(-19),(-682300),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-28213),5032,18461,43037,43037,24576,0,(-33169)],#[(-46674),(-57344),0,110592,110592,(-8192),(-41361),(-59822)]],(-21),(-13713),2^60⟩),(⟨EasternCensus.owner75,false,#[#[10240,0,(-10240),(-1112),(-1652),8588,18828,11066],#[(-686781),(-694543),(-684303),(-674063),(-674603),(-520380),(-675715),(-685955)]],(-14),(-675715),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-254204),(-264444),(-259161),(-269401),(-269401),(-259161),(-269401),(-259161)],#[0,10240,0,10240,10240,0,5283,(-4957)]],(-14),(-259161),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-22528),6144,(-22528),(-14336),(-14336),(-22528),0,22528],#[(-36864),(-14336),8192,0,0,8192,(-14336),74124]],(-14),(-14336),2^60⟩,⟨EasternCensus.owner76,true,#[#[184661,213333,184661,192853,192853,184661,213333,184661],#[4957,(-85981),(-63453),(-71645),(-71645),(-63453),(-85981),0]],(-14),121208,2^60⟩),(⟨EasternCensus.owner77,false,#[#[(-72325),(-122269),(-162403),(-182883),(-162403),(-141923),(-122269),(-72325)],#[(-40134),(-19654),0,20480,47741,20480,0,(-40134)]],(-14),(-141923),2^60⟩,⟨EasternCensus.owner77,true,#[#[82855,29607,0,(-7223),(-7223),13257,33737,83681],#[(-846342),(-825862),(-805382),(-758466),(-784902),(-792124),(-812604),(-840470)]],(-14),(-792125),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,(-12288),22027,(-10764),(-11305),983,(-11305),826],#[157,12288,0,12288,11747,983,13271,983]],(-14),983,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-270152),(-269094),(-251993),(-284761),(-284761),(-272473),(-274125),(-275109)],#[2635,1652,0,18034,14336,0,(-3379),(-2322)]],(-14),(-272474),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-14732),0,(-16384),(-45056),(-45056),(-28672),0,(-13906)],#[(-31150),(-45056),(-16384),0,0,(-28672),(-45056),(-30324)]],(-14),(-45056),2^60⟩,⟨EasternCensus.owner81,true,#[#[16419,28672,0,(-16384),(-16384),0,28672,11462],#[17210,0,28672,45056,45056,28672,0,12253]],(-14),28672,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[30720,0,(-30720),(-61440),(-61440),(-30720),0,10670],#[(-10670),0,30720,61440,61440,30720,0,(-30720)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[4957,(-7366),(-38086),(-68806),(-68806),(-38086),(-7366),0],#[0,7366,44230,68806,68806,38086,7366,(-4957)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[0,(-16384),(-65536),(-10143),(-35260),(-114688),(-137280),(-186432)],#[16384,0,(-49152),(-71744),(-120896),205964,(-120896),(-170048)]],(-14),(-170048),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-104004),(-95461),(-79077),0,(-37993),(-21609),(-5225),3318],#[0,8543,24927,41311,66011,82395,98779,107322]],(-14),3318,2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],3,(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,257942,156887,471668,183296,497681,391168,602331,164864,3118080,155648,315733,819110,1027288,315733,338995,315733,315737,315734,315735,315733,4887552,315733,315733,783483,315741,180224,6974464,154426,1259538,460800,315734,574481,6773760,32768,408576,443392,1703352,32768,5152768,32768,315734,3385344,243747,32768,7275520,183296,315736,315733,1032368,32768,4811776,523281,4963328,498920,409600,32768,8881152,32768,505030,1554617,315734],#[0,2849562,1939424,1550732,1549906,1953454,0,0,0,1553285,897024,602112,602112,897024,1548254,2869657,1932533,899472,360448,131072,131072,360448,897024,1947680,1553751,602112,131072,0,0,131072,602112,1550607,1553210,602112,131072,0,0,131072,602112,1548254,0,897024,360448,131072,131072,360448,897024,0,0,1563449,897024,602112,602112,897024,1566685,0,0,2872910,1927565,1550732,1550732,1936181,2861050,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank15,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank18,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank27,bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[],#[14],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114862333821189694
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1812)⟩,⟨1,1,2872⟩),(5,⟨1,1,0⟩,⟨1,1,(-826)⟩),(8,⟨1,1,1812⟩,⟨1,1,(-3698)⟩),(10,⟨1,1,(-540)⟩,⟨1,1,(-720)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=15 → s≠58) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked15:∀s:Cell,s≠58 → chart.extra 15 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠15 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h15
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq15:i=15
 · subst i; exact blocked15 s (h15 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq15) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m77,m77,m77,m77,m77,m77,m77,m77,m77,m77,m77,m2,m77,m77,m77,m75,m77,m54,m77,m77,m77,m77,m77,m4,m77,m77,m77,m77,m77,m5,m77,m77,m77,m77,m77,m7,m77,m77,m77,m77,m77,m9,m77,m77,m55,m77,m77,m10,m77,m77,m77,m77,m77,m8,m77,m50,m77,m77,m77,m12,m77,m77,m77,m77]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1812) #[0,6342,12684,19026,25368,31710,38052,44394,50736,57078,63420]) (.straight 1 2872 #[0,(-10052),(-20104),(-30156),(-40208),(-50260),(-60312),(-70364),(-80416),(-90468),(-100520)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 (-826) #[0,2891,5782,8673,11564,14455,17346,20237,23128,26019]) rfl rfl rfl EasternCensus.covers24,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1812 #[0,(-6342),(-12684),(-19026),(-25368),(-31710)]) (.straight 1 (-3698) #[0,12943,25886,38829,51772,64715]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 (-540) #[0,1890,3780,5670,7560]) (.straight 1 (-720) #[0,2520,5040,7560,10080]) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-81951),(-196608),(-172032),(-147456),(-122880),(-98304),(-73728),(-52026),(-27450),(-2874),21702,46278,70854,95430,117132]) (.tiny #[212992,188416,163840,155648,131072,122880,114688,106496,81920,73728,49152,49978,32768,24576,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,102776,123563,(-4096)]) (.straight 1 0 #[0,57309,(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0]) (.tiny #[162761,133263,132437,132437,132437,132437,131611,131611,130785,130785,130785,130785,129959,129959,129133]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharte414f51283
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta9f0d89783
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,19,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,23,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,16,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner16,false,(Array.replicate 9 #[924,660,396,132,(-132),(-396),(-660),(-924)]),(-72),(-1188),2^60⟩,⟨EasternCensus.owner16,true,(Array.replicate 9 #[(-924),(-660),(-396),(-132),132,396,660,924]),(-58),(-660),2^60⟩),(⟨EasternCensus.owner35,false,#[#[2048,0,2048,11264,11264,(-4096),(-14336),(-28672)],#[(-60180),(-58132),301479,(-58132),204047,224204,337319,(-90900)]],(-6),(-56084),2^60⟩,⟨EasternCensus.owner35,true,#[#[0,6144,8192,11516,8192,6144,4096,2048],#[15398,(-4096),(-6144),(-8192),(-10240),(-8192),(-2048),0]],(-14),0,2^60⟩)),((⟨EasternCensus.owner44,false,(Array.replicate 5 #[252,180,108,36,(-36),(-108),(-180),(-252)]),(-44),(-324),2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[1799,1285,771,257,(-257),(-771),(-1285),(-1799)]),(-30),1285,2^60⟩),(⟨EasternCensus.owner52,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-19),(-59904),2^60⟩,⟨EasternCensus.owner52,true,(Array.replicate 4 #[(-7700),(-5500),(-3300),(-1100),1100,3300,5500,7700]),(-35),8136,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner60,false,#[#[(-22534),(-24576),(-26618),(-38906),(-38906),(-26618),(-38906),(-51194)],#[22534,10246,8204,480286,0,8204,(-4084),(-16372)],#[20480,24576,28672,24576,24576,8204,4108,0]],(-24),(-30702),2^60⟩,⟨EasternCensus.owner60,true,#[#[20205,20468,16372,4084,3833,38349,0,20205],#[12025,(-263),0,183098,183350,17618,(-20732),13785],#[16372,16636,12540,12288,8192,(-4096),0,(-4096)]],(-14),16108,2^60⟩),(⟨EasternCensus.owner65,false,#[#[172032,0,207872,129024,129024,147456,153600,172032],#[(-777509),0,(-654629),(-611621),(-580901),(-562469),(-544037),(-537893)]],(-26),(-384293),2^60⟩,⟨EasternCensus.owner65,true,#[#[0,(-61440),(-67584),(-49152),(-43008),(-24576),(-18432),0],#[(-139324),(-120892),(-114748),0,(-90172),(-71740),(-65596),(-71740)]],(-16),(-133180),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[72357,92837,113317,133797,174745,174757,184122,192314],#[(-40960),(-20480),0,61093,110580,61440,70806,78998],#[(-271312),(-261946),(-237370),(-212794),(-188218),(-180026),(-159546),(-151354)]],(-28),0,2^60⟩,⟨EasternCensus.owner68,true,#[#[40385,32193,24001,24576,24828,8192,0,(-8192)],#[32193,24001,15809,16384,8192,0,(-8192),(-16384)],#[8192,0,(-8192),(-7617),57200,(-24001),(-32193),(-29271)]],(-14),32193,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-834338),(-834338),(-834338),(-834338),(-834338),(-834338),(-834338),(-834338)],#[891682,830242,830242,830242,830242,830242,830242,891682],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,(-62464),(-62464),(-62464),(-61440),(-62464),(-62464),0],#[21504,0,0,21504,21504,0,0,21504]],(-21),(-58368),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-754978),(-754978),(-754978),(-754978),(-754978),(-754978),(-754978),(-754978)],#[753442,753442,753442,753442,753442,753442,753442,791330],#[(-3072),(-3072),0,(-3072),(-3072),0,(-3072),(-3072)]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,(-37888),(-37888),(-37888),(-37888),(-37888),(-37888),0],#[628514,628514,628514,628514,628514,628514,628514,628514]],(-21),595234,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-32301),0,24576,24576,0,0,(-24576),(-32301)],#[54458,7725,512373,183050,170762,0,146805,(-24576)]],(-19),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-139995),0,(-17115),7461,7461,(-263),(-24839),(-49415)],#[(-542165),(-574414),(-525262),(-390290),(-392489),(-525262),(-549838),(-557563)]],(-21),(-547030),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[548906,548642,558882,548642,548642,538402,538666,548906],#[(-10240),0,263,(-9977),(-9977),(-20217),(-9977),(-10240)]],(-14),538665,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,10240,9977,(-263),(-263),9977,(-263),0],#[9977,10240,0,10240,10240,0,(-263),9977]],(-14),9977,2^60⟩),(⟨EasternCensus.owner76,false,#[#[51200,28672,0,(-8192),(-8192),0,22528,311296],#[0,(-86016),(-48128),(-55296),(-55296),(-63488),(-86016),(-114688)]],(-14),(-63488),2^60⟩,⟨EasternCensus.owner76,true,#[#[987938,1016610,987938,979746,979746,987938,1016610,1299234],#[(-114688),(-86016),(-48128),(-55296),(-55296),(-48128),(-86016),0]],(-14),924450,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[80776,30600,16719,0,0,16719,37199,80525],#[0,20480,232520,57679,57679,40960,27079,6599]],(-14),57679,2^60⟩,⟨EasternCensus.owner77,true,#[#[727842,664792,644312,647318,647066,667546,681427,727842],#[(-87585),(-67105),(-53224),(-32744),(-17630),(-29989),(-50469),(-67117)]],(-14),614322,2^60⟩),(⟨EasternCensus.owner78,false,#[#[535330,530648,558619,525090,525090,510754,523042,535330],#[110340,122628,134916,122628,122892,108292,115023,110340]],(-14),645670,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-2048),263,0,(-12288),(-12288),0,(-12288),(-2048)],#[(-10240),0,(-12288),0,0,(-12288),(-12551),(-10240)]],(-14),(-12288),2^60⟩)),((⟨EasternCensus.owner81,false,#[#[(-694050),(-681762),(-710434),(-727842),(-727842),(-710434),(-681762),(-653090)],#[653090,681762,710434,727842,727842,710434,681762,694050]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[221184,12288,(-1024),(-33792),(-33792),(-1024),12288,0],#[0,(-12288),16384,33792,33792,16384,(-12288),0]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[43008,30720,0,(-25600),(-25600),0,30720,43008],#[(-43008),(-30720),0,25600,25600,0,(-30720),(-43008)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-479010),(-663330),(-694050),(-719650),(-719650),(-694050),(-663330),(-651042)],#[651042,663330,694050,719650,719650,694050,663330,651042]],(-14),0,2^60⟩)))
def axisTuples4:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[65536,49152,383281,49152,0,(-16384),0,(-16384)],#[16384,0,16384,0,(-16384),(-65536),(-49152),(-65536)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-16384),0,65536,970,17354,33738,17354],#[(-33738),(-50122),(-33738),(-17354),(-32768),(-16384),0,(-16384)]],(-14),(-16384),2^60⟩)
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],(-3),(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank20:Tariff:=.one ⟨#[19,59],(-10),0⟩ 39
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,250648,155648,487425,183296,500763,419614,583411,164864,3118080,155648,807943,824320,1125155,(-678690),1126941,(-571682),3325952,935677,1125155,1125154,4887552,1125155,1125154,727425,807621,(-518946),6974464,(-465698),1462404,461824,1125154,576512,6773760,32768,1125154,444416,1873716,32768,5152768,32768,987169,3385344,188416,32768,7275520,183296,1125160,444416,1125157,32768,4811776,525312,4963328,1125154,1125154,32768,8881152,32768,1125154,1125162,1125161],#[0,2815046,1943023,1548539,1548288,1949619,0,0,0,1573123,896000,602112,602112,896000,1548288,2810659,0,896000,360448,131072,131072,360448,896000,0,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,1548288,1941175,896000,360448,131072,131072,360448,896000,0,0,1548551,896000,602112,602112,902598,1554425,0,0,2889130,1941175,1548288,1548288,1941967,2867411,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank15,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank18,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank27,bank28,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank30,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1 axisTuples4.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[9],#[10],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,10,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433324363326
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-264)⟩,⟨1,1,264⟩),(8,⟨1,1,(-72)⟩,⟨1,1,(-514)⟩),(9,⟨1,1,12288⟩,⟨1,1,2200⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m78,m78,m78,m78,m78,m78,m78,m78,m78,m78,m78,m2,m78,m78,m78,m78,m78,m79,m78,m80,m78,m78,m78,m4,m78,m78,m78,m78,m78,m5,m78,m78,m78,m78,m78,m7,m78,m78,m78,m78,m78,m9,m78,m78,m41,m78,m78,m10,m78,m78,m78,m78,m78,m8,m78,m50,m78,m78,m78,m12,m78,m78,m78,m78]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-264) #[0,924,1848,2772,3696,4620,5544,6468,7392,8316]) (.straight 1 264 #[0,(-924),(-1848),(-2772),(-3696),(-4620),(-5544),(-6468),(-7392),(-8316)]) rfl rfl rfl EasternCensus.covers16,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-72) #[0,252,504,756,1008,1260]) (.straight 1 (-514) #[0,1799,3598,5397,7196,8995]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 2200 #[0,(-7700),(-15400),(-23100),(-30800)]) rfl rfl rfl EasternCensus.covers52,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-12288),(-14330),(-16372),(-28660),(-30702),(-30702),(-38906),(-40948),(-42990),(-55278),(-55278),(-42990),(-55278),(-67566)]) (.tiny #[32230,19942,20205,16109,3821,3570,(-527),(-264),(-4360),(-16648),(-16899),17617,(-20732),(-527),33990]) rfl rfl rfl EasternCensus.covers60,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[31397,51877,72357,92837,113317,133797,143162,151354,171834,192314,212795,245562,253754,263120,271312]) (.tiny #[72578,64386,56194,48002,39810,40385,32193,24001,15809,7617,8192,0,(-8192),(-16384),(-24576)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,(-834338),(-4096),(-4096)]) (.straight 1 0 #[0,0,(-62464),(-62464)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-754978),(-1536),(-4608)]) (.straight 1 0 #[0,0,(-37888),590626]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.1 axisTuples4.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharta9f0d89783
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartac07119b4d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,16,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner7,false,(Array.replicate 12 #[(-5285),(-3775),(-2265),(-755),755,2265,3775,5285]),(-79),(-4018),2^60⟩,⟨EasternCensus.owner7,true,(Array.replicate 12 #[0,0,0,0,0,0,0,0]),(-91),512,2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[4025,2875,1725,575,(-575),(-1725),(-2875),(-4025)]),(-76),(-3450),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-4025),(-2875),(-1725),(-575),575,1725,2875,4025]),(-72),1150,2^60⟩)),((⟨EasternCensus.owner24,false,(Array.replicate 9 #[(-12334),(-8810),(-5286),(-1762),1762,5286,8810,12334]),(-66),5286,2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-70),0,2^60⟩),(⟨EasternCensus.owner35,false,#[#[(-2610),0,6144,8192,11589,5582,0,(-24576)],#[(-319584),(-226020),(-310830),(-308782),0,25864,(-327214),(-341550)]],(-6),(-311392),2^60⟩,⟨EasternCensus.owner35,true,#[#[(-1384),4760,10343,4760,(-1384),0,4199,0],#[2048,0,2048,3432,1384,(-4760),1384,3432]],(-14),2048,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-16359),(-11685),(-7011),(-2337),2337,7011,11685,16359]),(-44),20455,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[4025,2875,1725,575,(-575),(-1725),(-2875),(-4025)]),(-30),2875,2^60⟩),(⟨EasternCensus.owner65,false,#[#[20682,(-129024),(-73728),(-10850),0,77386,24576,45351],#[(-67584),0,716088,473992,129024,149799,168231,174375]],(-26),198951,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-190464),(-147456),10966,(-49152),(-18432),0,6144,23672],#[(-164984),(-147456),(-141312),(-9863),(-43008),0,30720,49152]],(-16),(-135168),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[57344,(-8192),0,24576,32768,24576,49152,57344],#[(-24576),0,8192,32768,40960,32768,57344,65536],#[(-148182),(-123606),(-115414),(-90838),0,(-90838),(-66262),(-58070)]],(-28),(-25302),2^60⟩,⟨EasternCensus.owner68,true,#[#[15658,0,(-15658),(-16292),(-8192),(-40141),(-55799),(-71457)],#[(-268968),(-284626),(-300284),(-300917),(-309109),(-324767),(-340425),(-356083)],#[15658,0,(-15658),(-16292),(-24484),(-40141),(-55799),(-71457)]],(-14),(-332234),2^60⟩),(⟨EasternCensus.owner70,false,#[#[0,16922,3123,4634,4634,4634,16922,7757],#[0,0,1510,3123,4634,4634,4634,72310],#[11315,0,0,1613,3627,3123,3123,25412]],(-21),11852,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4096),8192,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[55091,0,0,0,0,0,0,0],#[15744,0,0,0,0,0,0,15744]],(-21),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-6041),(-6041),(-3776),(-1510),0,0,0,2265],#[614876,602691,604201,606467,617316,608732,608732,639545],#[503043,505308,507574,509084,509084,509084,515125,517139]],(-21),1116382,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,29862],#[0,0,0,0,10880,0,0,29862],#[0,0,0,0,0,0,289,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-98304),(-49152),(-16384),0,0,(-16384),(-49152),(-96852)],#[(-984420),(-935268),(-902500),(-716947),(-886116),(-902500),(-935268),(-982968)]],(-21),(-980920),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-361426),(-312274),(-279506),(-263122),(-263122),(-264560),(-280944),(-313712)],#[0,1438,34206,251925,50590,34206,1438,0]],(-21),(-261074),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-51707),(-24576),0,4093,13432,(-20483),(-45059),(-37611)],#[(-73728),(-24576),0,94229,103568,(-17127),(-41703),(-37611)]],(-19),(-34539),2^60⟩,⟨EasternCensus.owner74,true,#[#[36866,99385,69373,93949,93949,93949,69373,44191],#[(-122880),(-49152),0,24576,114712,0,(-25182),(-25182)]],(-21),71839,2^60⟩),(⟨EasternCensus.owner75,false,#[#[445238,434998,441769,431529,442378,452618,459666,469906],#[(-24668),(-14428),(-7380),3469,15470,3469,10240,0]],(-14),445238,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-7326),(-17566),(-27806),(-24891),(-24281),11312,(-10240),0],#[0,10240,14041,24281,24891,27806,17566,7326]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-28672),0,(-28672),(-25114),(-25114),(-28672),0,(-28672)],#[0,(-67584),(-45056),(-48614),(-48614),(-39015),(-67584),24668]],(-14),(-73728),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-22528),6144,(-22528),(-18970),(-18970),(-22528),0,(-22528)],#[22528,0,22528,18970,18970,22528,0,78156]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[47563,27083,6603,6534,6534,0,20480,47563],#[0,20480,40960,76043,76043,34357,13877,(-6603)]],(-14),40960,2^60⟩,⟨EasternCensus.owner77,true,#[#[605956,586038,550393,529913,564928,563544,585476,605956],#[(-55563),6603,(-13151),20480,20480,0,(-20480),(-55563)]],(-14),550393,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-5517),0,12288,0,12463,24751,12463,20603],#[(-26121),(-17980),(-30268),(-17805),(-3322),(-17805),(-5517),0]],(-14),(-5518),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,7048,44118,(-226),2432,14720,2432,7326],#[(-277),4617,(-7671),8425,7274,7274,0,7048]],(-14),7048,2^60⟩),(⟨EasternCensus.owner81,false,#[#[1053508,863044,843536,814864,814864,834372,863044,1078176],#[(-34816),(-28672),0,19507,19507,(-9165),(-28672),(-10148)]],(-14),834371,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,4428,(-22733),(-43751),(-43751),(-22733),4428,0],#[(-43751),(-48179),(-21018),0,0,(-21018),(-48179),(-43751)]],(-14),(-43751),2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[64471,58419,27699,0,0,27699,58419,89139],#[(-89139),(-58419),(-27699),0,0,(-27699),(-58419),(-64471)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[20148,0,(-27699),(-58419),(-58419),(-27699),0,176460],#[(-20148),0,27699,58419,58419,27699,0,(-20148)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[16384,0,(-18305),(-1921),(-1195),(-67457),(-57344),(-73728)],#[0,(-16384),(-6271),19031,(-71807),(-55423),(-71807),(-90112)]],(-14),(-73728),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-79906),(-96290),(-79906),0,(-14370),(-30754),(-14370),(-2336)],#[(-93955),(-81920),(-65536),(-81920),22562,(-16384),0,(-16384)]],(-14),(-96291),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],(-3),(-7)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,142553,253306,160934,489409,183296,505810,392026,608210,164864,3118080,155648,699595,823847,964562,156186,914411,183296,1015904,1015902,1015901,97766,4887552,1015901,618912,769061,1500240,1015901,6974464,223232,1015903,461659,360986,582610,6773760,32768,1015901,444250,1015903,32768,5152768,32768,1009368,3385344,281114,32768,7275520,183296,1140690,447374,1015905,32768,4811776,531410,4963328,1015902,380928,32768,8881152,32768,436224,1574266,1174909],#[0,2826111,1922209,1529856,1529856,1940600,0,0,0,1563932,892391,602112,602112,892391,1533920,2880873,0,894462,360448,131072,131072,360448,893901,1936232,1540428,602112,131072,0,0,131072,602112,1540428,1543952,602112,131072,0,0,131072,602112,1551278,1931774,898431,360448,131072,131072,360448,898431,0,0,1551000,899941,602112,602112,899941,1558325,0,0,2876899,1940274,1554524,1554524,1958670,2876900,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank7,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank15,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank18,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank27,bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3],#[5],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[3,6,18],#[19],#[4,5,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,25],#[3,17],#[4,26],#[],#[],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073701163007,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332751934
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,1510⟩,⟨1,1,0⟩),(4,⟨1,1,(-1150)⟩,⟨1,1,1150⟩),(5,⟨1,1,3524⟩,⟨1,1,0⟩),(8,⟨1,1,4674⟩,⟨1,1,(-1150)⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → (i=19 → s≠23) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have blocked19:∀s:Cell,s≠23 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17 h19
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17 eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m81,m81,m81,m81,m81,m81,m81,m81,m81,m81,m81,m2,m81,m81,m81,m81,m81,m56,m81,m78,m81,m81,m81,m4,m81,m81,m81,m81,m81,m5,m81,m81,m81,m81,m81,m7,m81,m81,m81,m81,m81,m9,m81,m81,m41,m81,m81,m10,m81,m81,m81,m81,m81,m8,m81,m50,m81,m81,m81,m12,m81,m81,m81,m81]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 1510 #[0,(-5285),(-10570),(-15855),(-21140),(-26425),(-31710),(-36995),(-42280),(-47565),(-52850),(-58135),(-63420)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers7,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-1150) #[0,4025,8050,12075,16100,20125,24150,28175,32200,36225,40250]) (.straight 1 1150 #[0,(-4025),(-8050),(-12075),(-16100),(-20125),(-24150),(-28175),(-32200),(-36225),(-40250)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 3524 #[0,(-12334),(-24668),(-37002),(-49336),(-61670),(-74004),(-86338),(-98672),(-111006)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers24,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 4674 #[0,(-16359),(-32718),(-49077),(-65436),(-81795)]) (.straight 1 (-1150) #[0,4025,8050,12075,16100,20125]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[32768,(-32768),(-24576),0,8192,0,24576,32768,57344,65536,57344,81920,90112,114688,122880]) (.tiny #[(-253310),(-268968),(-284626),(-300284),(-315942),(-316576),(-324767),(-340425),(-356083),(-371741),(-372375),(-380566),(-396224),(-411882),(-427540)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,0,1510,3123,4633,4634,4634,6144,7757,9267,9268,9268,12391,12391,80067]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[608835,596650,596650,598160,600425,602691,602691,602691,604201,606466,608732,608732,608732,610997,641810]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137589+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartac07119b4d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5234f0b0d9
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,44,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,2,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner13,false,(Array.replicate 10 #[8484,6060,3636,1212,(-1212),(-3636),(-6060),(-8484)]),(-76),(-7648),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-8484),(-6060),(-3636),(-1212),1212,3636,6060,8484]),(-72),2048,2^60⟩),(⟨EasternCensus.owner24,false,(Array.replicate 9 #[(-5852),(-4180),(-2508),(-836),836,2508,4180,5852]),(-70),5852,2^60⟩,⟨EasternCensus.owner24,true,(Array.replicate 9 #[5852,4180,2508,836,(-836),(-2508),(-4180),(-5852)]),(-66),(-2508),2^60⟩)),((⟨EasternCensus.owner35,false,#[#[(-12288),(-2048),4096,6144,4096,0,(-2048),8192],#[(-293342),(-283102),(-182340),(-66492),0,(-283102),(-293342),(-307678)]],(-6),(-287198),2^60⟩,⟨EasternCensus.owner35,true,#[#[(-4096),(-2048),0,(-2048),5052,0,(-7236),(-13380)],#[(-500446),(-502494),(-508638),(-475665),(-477338),(-513826),(-511778),(-509730)]],(-14),(-513826),2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-44),18432,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-30),10240,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner52,false,(Array.replicate 4 #[(-31178),(-22270),(-13362),(-4454),4454,13362,22270,31178]),(-23),(-25188),2^60⟩,⟨EasternCensus.owner52,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-31),1536,2^60⟩),(⟨EasternCensus.owner65,false,#[#[(-479676),(-412092),(-243405),(-284740),(-283068),(-264636),(-258492),(-240060)],#[(-1144354),(-411170),(-1021474),(-626210),(-708130),(-929314),(-910882),(-904738)]],(-26),(-1163230),2^60⟩,⟨EasternCensus.owner65,true,#[#[(-159744),(-153600),13380,(-25156),(-14916),(-6144),0,6144],#[(-141312),(-135168),(-129024),(-73728),50825,0,141503,24576]],(-16),(-129024),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-107063),(-82487),(-57911),0,(-25143),(-16951),7625,15817],#[(-32768),(-8192),0,24576,49152,57344,81920,90112],#[(-24576),0,8192,32768,124921,65536,90112,98304]],(-28),81353,2^60⟩,⟨EasternCensus.owner68,true,#[#[31635,24009,15817,7625,0,(-57344),37424,29232],#[32201,24009,16384,8192,0,(-57344),(-64969),(-73161)],#[105363,97171,89545,81353,56777,15817,8192,0]],(-14),63835,2^60⟩),(⟨EasternCensus.owner70,false,#[#[266240,266240,253952,253952,253952,253952,253952,253952],#[12288,0,0,0,0,0,0,0],#[11196,0,0,11196,0,0,0,24576]],(-21),258048,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,52156],#[(-22084),(-33792),(-33792),(-33792),(-33792),(-33792),(-33792),(-33792)]],(-21),(-29696),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,(-16964),(-16964),(-16964),(-4676),(-16964),(-16964),(-16964)],#[0,751,0,0,0,0,9114,13380]],(-21),(-12356),2^60⟩,⟨EasternCensus.owner72,true,#[#[226304,226304,226304,226304,226304,226304,226304,226304],#[46660,17988,17988,30276,17988,17988,17988,17988],#[11708,5939,0,0,0,0,0,0]],(-21),248900,2^60⟩),(⟨EasternCensus.owner73,false,#[#[(-1076122),(-1048951),(-1016183),(-999799),(-999799),(-1016183),(-964028),(-1047245)],#[(-319502),(-270350),(-237582),1673,0,(-128635),(-29764),(-268643)]],(-21),(-1266395),2^60⟩,⟨EasternCensus.owner73,true,#[#[0,49152,81920,145033,154522,81920,65536,32768],#[(-32768),16384,49152,65536,65536,49152,16384,0]],(-21),100352,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-29047),0,24576,24576,48381,24911,(-64819),(-15667)],#[(-9161),0,69475,73728,143066,108080,136602,(-15667)]],(-19),11981,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-595197),(-604877),(-555725),(-531149),(-531149),(-534869),(-559445),(-606904)],#[(-1315345),(-1241617),(-1192465),(-1099930),(-1089690),(-1192465),(-1239924),(-1243645)]],(-21),(-1771722),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-176196),(-176401),(-166161),(-176401),(-174729),(-139913),(-162816),(-152576)],#[0,10240,11913,22153,26249,13585,23825,23620]],(-14),(-152576),2^60⟩,⟨EasternCensus.owner75,true,#[#[11913,1673,24576,(-10240),0,24576,0,205],#[10035,10240,0,10240,20480,10240,8567,(-1673)]],(-14),10240,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,28672,0,8192,8192,0,28672,0],#[54204,(-22528),0,(-8192),(-8192),0,(-22528),67584]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[307200,284672,256000,264192,264192,256000,278528,256000],#[117111,28672,51200,43008,43008,51200,28672,0]],(-14),307200,2^60⟩),(⟨EasternCensus.owner77,false,#[#[88078,40960,20480,0,0,14350,32597,88078],#[(-8192),8363,26610,40960,62949,20480,0,(-20480)]],(-14),40960,2^60⟩,⟨EasternCensus.owner77,true,#[#[88078,40960,20480,0,(-9701),27730,48210,88078],#[(-777305),(-756825),(-719394),(-698914),(-698914),(-729095),(-749575),(-770055)]],(-14),(-708615),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[0,751,37410,751,2423,36297,11332,23620],#[(-644335),(-632047),(-635426),(-621090),(-616994),(-633754),(-621466),(-613990)]],(-14),(-620715),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-190839),(-200124),(-199748),(-212036),(-201796),(-189508),(-201796),(-202547)],#[11708,10957,(-1331),10957,23245,8909,9284,0]],(-14),(-190840),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-16384),0,(-28672),(-45056),(-45056),(-12288),0,28672],#[(-45056),(-16384),12288,28672,28672,12288,(-16384),0]],(-14),(-16384),2^60⟩,⟨EasternCensus.owner81,true,#[#[286720,258048,229376,212992,212992,229376,258048,243337],#[(-13961),(-28672),0,16384,16384,0,(-28672),(-57344)]],(-14),229376,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[69632,61440,30720,0,0,30720,61440,83012],#[(-83012),(-61440),(-30720),0,0,(-24576),(-61440),(-69632)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-186743),(-217463),(-248183),(-248183),(-217463),(-186743),(-156023)],#[(-57344),(-26624),4096,34816,34816,4096,(-26624),(-48196)]],(-14),(-213367),2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-915825),(-932209),(-931280),(-947664),(-964048),(-994755),(-993826),(-1010210)],#[0,(-16384),(-15456),29607,(-62546),(-78930),(-78001),(-94385)]],(-14),(-1010211),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-89184),(-90487),(-74103),0,(-8567),7817,24201,22897],#[(-97000),(-98304),(-81920),(-65536),28672,0,16384,15080]],(-14),(-74104),2^60⟩))
def bank7:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank15:Tariff:=.one ⟨#[29,44,59],(-7),(-3)⟩ 14
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,257128,160664,479146,183296,502304,413438,604704,164864,3118080,155648,409600,815000,943541,409600,409600,409600,409603,409600,409600,409600,4887552,487986,409600,768802,411291,409600,6974464,36489,409599,460800,356352,579104,6773760,32768,409600,443392,1726090,32768,5152768,32768,1025570,3385344,350208,32768,7275520,183296,409598,409600,409600,32768,4811776,527904,4963328,508996,409600,32768,8881152,32768,409600,409601,1398960],#[0,2817115,0,1540680,1539008,1936694,0,0,0,1545696,897024,602112,602112,897024,1539757,2833160,1931436,898134,360448,131072,131072,360448,897024,1936694,1550712,602112,131072,0,0,131072,602112,1539008,1552384,602112,131072,0,0,131072,602112,1540680,1930322,897024,360448,131072,131072,360448,897024,0,0,1554057,897024,602112,602112,897024,1559108,0,0,2891379,1947272,1552384,1562624,1950072,2874663,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank10,bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),bank15,(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank18,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank27,bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[9],#[5],#[],#[],#[],#[14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[4,5,8,20],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,25],#[17],#[4,26],#[],#[],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332817466
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2424)⟩,⟨1,1,2424⟩),(5,⟨1,1,1672⟩,⟨1,1,(-1672)⟩),(8,⟨1,1,4096⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,8908⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=17 → s≠2) → chart.extra i s=true:=by
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h17
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m2,m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m57,m4,m57,m57,m57,m57,m57,m5,m57,m57,m57,m57,m57,m7,m57,m57,m57,m57,m57,m9,m57,m57,m52,m57,m57,m10,m57,m57,m57,m57,m57,m8,m57,m50,m57,m57,m57,m12,m57,m57,m57,m57]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2424) #[0,8484,16968,25452,33936,42420,50904,59388,67872,76356,84840]) (.straight 1 2424 #[0,(-8484),(-16968),(-25452),(-33936),(-42420),(-50904),(-59388),(-67872),(-76356),(-84840)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1672 #[0,(-5852),(-11704),(-17556),(-23408),(-29260),(-35112),(-40964),(-46816),(-52668)]) (.straight 1 (-1672) #[0,5852,11704,17556,23408,29260,35112,40964,46816,52668]) rfl rfl rfl EasternCensus.covers24,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344),(-71680)]) (.straight 1 (-4096) #[0,14336,28672,43008,57344,71680]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8908 #[0,(-31178),(-62356),(-93534),(-124712)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers52,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-139831),(-115255),(-107063),(-82487),(-57911),(-49719),(-25143),(-16951),7625,15817,40393,64969,73161,97737,105929]) (.tiny #[63836,55644,48018,39826,31634,(-25709),(-33335),(-41527),(-49719),(-57344),(-114688),(-122313),(-130505),(-35737),(-43929)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,253952,253952,253952]) (.straight 1 0 #[0,0,0,(-33792)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,(-16964),(-16964)]) (.straight 1 0 #[0,226304,244292,244292]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.1 axisTuples4.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart5234f0b0d9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart95ead92d47
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,53,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,55,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner5,false,(Array.replicate 13 #[(-154),(-110),(-66),(-22),22,66,110,154]),(-83),314,2^60⟩,⟨EasternCensus.owner5,true,(Array.replicate 13 #[0,0,0,0,0,0,0,0]),(-91),512,2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[259,185,111,37,(-37),(-111),(-185),(-259)]),(-76),(-222),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-8967),(-6405),(-3843),(-1281),1281,3843,6405,8967]),(-72),2048,2^60⟩)),((⟨EasternCensus.owner23,false,(Array.replicate 10 #[(-1225),(-875),(-525),(-175),175,525,875,1225]),(-70),0,2^60⟩,⟨EasternCensus.owner23,true,(Array.replicate 10 #[658,470,282,94,(-94),(-282),(-470),(-658)]),(-70),0,2^60⟩),(⟨EasternCensus.owner35,false,#[#[(-2048),0,6144,8192,16144,0,0,10360],#[0,6144,8192,10240,8192,2048,455126,(-22528)]],(-6),8192,2^60⟩,⟨EasternCensus.owner35,true,#[#[(-43008),(-36864),(-34816),(-36864),(-36864),(-45056),(-43008),(-44318)],#[1310,0,212805,0,(-6144),(-8192),(-2048),0]],(-14),(-43008),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-1484),(-1060),(-636),(-212),212,636,1060,1484]),(-44),1908,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[9625,6875,4125,1375,(-1375),(-4125),(-6875),(-9625)]),(-30),6875,2^60⟩),(⟨EasternCensus.owner65,false,#[#[0,201889,122880,196258,196608,261689,221184,215040],#[(-67584),0,466218,449336,363744,147456,153600,147456]],(-26),368640,2^60⟩,⟨EasternCensus.owner65,true,#[#[0,204575,247746,210695,196608,254192,221184,227328],#[(-1180302),(-1174158),(-1168014),(-1044719),(-1045134),(-1002126),(-971406),(-952974)]],(-16),(-946830),2^60⟩)),((⟨EasternCensus.owner67,false,#[#[17885,9693,(-8192),0,(-43),(-4182),4010,1990],#[(-2033),(-4053),4139,0,(-43),8149,(-43),(-17928)]],(-14),(-43),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-386051),(-394243),(-402435),(-403807),(-403619),(-395427),(-395658),(-386051)],#[(-923651),(-979392),(-979623),(-971431),(-921301),(-972615),(-980807),(-988999)]],(-14),(-1375050),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-131072),1415,(-98304),(-8192),(-32768),(-24576),0,8192],#[131072,155648,163840,233285,229376,237568,262144,270336],#[(-1022652),(-998076),(-989884),(-940732),(-924348),(-916156),(-891580),(-883388)]],(-28),(-744124),2^60⟩,⟨EasternCensus.owner68,true,#[#[90112,81920,73728,65536,57344,40960,24576,8192],#[73728,65536,57344,49152,24576,8192,0,(-8192)],#[73728,65536,57344,107681,32768,8192,0,(-8192)]],(-14),155648,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[12288,12331,0,43,43,43,12331,12374],#[51090,(-12374),(-12331),(-12331),(-12331),(-12331),(-12288),0],#[22547,(-43),(-43),0,0,0,0,24696]],(-21),(-8235),2^60⟩,⟨EasternCensus.owner70,true,#[#[60936,60936,60936,60936,60936,60936,60936,60936],#[0,(-65032),(-65032),(-65032),(-65032),(-65032),(-65032),(-1310)],#[24029,0,0,0,0,0,0,22719]],(-21),0,2^60⟩),(⟨EasternCensus.owner72,false,#[#[259518,259775,259818,260074,260074,260074,259947,260204],#[0,(-38761),(-38718),(-38461),(-38418),(-38588),(-38588),(-38332)],#[(-2029),(-2156),(-1900),(-1857),(-1550),(-1550),0,120]],(-21),223937,2^60⟩,⟨EasternCensus.owner72,true,#[#[127,0,127,127,127,0,0,0],#[0,(-127),(-127),0,0,(-127),(-127),(-127)],#[1437,127,127,127,127,127,0,127]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner73,false,#[#[(-32792),16360,49128,102262,65512,49152,32768,0],#[(-297358),(-248206),(-215438),350,0,(-215438),(-248206),(-264566)]],(-21),(-197006),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-65536),32794,16384,80037,77662,16384,0,(-32768)],#[(-1282902),(-1265208),(-1232440),(-1018825),(-1216056),(-1232440),(-1265208),(-1281592)]],(-21),(-1246776),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-73728),(-24576),0,0,0,0,(-6183),(-30759)],#[(-8332),0,24576,130314,0,(-6183),(-6183),(-6183)]],(-19),(-3111),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-537533),(-506654),(-506721),(-482145),(-482145),(-483704),(-490731),(-514881)],#[38063,0,74529,179466,179466,91891,42552,40993]],(-21),(-438081),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-16556),(-26796),(-16556),(-26796),(-26446),0,(-24346),(-14106)],#[(-12691),(-2451),(-10590),(-350),0,(-10240),0,(-10240)]],(-14),(-26797),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-102796),(-104383),(-112060),(-122300),(-114648),(-104408),(-114346),(-104106)],#[(-10240),0,(-9938),302,7954,(-2286),(-9962),(-11550)]],(-14),(-114346),2^60⟩),(⟨EasternCensus.owner76,false,#[#[313234,28672,0,8106,8106,0,22528,315684],#[(-45056),(-22528),43,(-8106),(-8106),0,(-22528),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[306740,14422,(-8106),0,0,(-8106),20566,(-8106)],#[75143,(-14422),8106,0,0,8106,(-14422),73833]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[20480,0,(-19065),(-39545),(-39545),(-19986),0,20480],#[(-60759),(-40279),(-20293),(-734),0,(-21214),(-40279),(-60759)]],(-14),(-40279),2^60⟩,⟨EasternCensus.owner77,true,#[#[88673,9463,16360,28648,28835,16921,37401,88673],#[(-41521),(-21041),(-561),47175,47363,0,6897,(-13583)]],(-14),16360,2^60⟩),(⟨EasternCensus.owner78,false,#[#[11986,0,12288,0,350,33468,2149,14437],#[(-14087),2664,(-12288),0,350,(-11938),350,(-11636)]],(-14),350,2^60⟩,⟨EasternCensus.owner78,true,#[#[1310,24,(-9701),(-21989),(-12288),0,(-12288),0],#[(-575844),(-563556),(-575844),(-563556),(-553856),(-566144),(-575869),(-577154)]],(-14),(-575845),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[11996,28672,0,(-16427),(-16470),0,28672,14446],#[(-14446),(-28672),0,16470,16427,129,(-28672),(-11996)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[248705,263190,234561,218090,218090,234561,263233,474325],#[(-11372),17300,45972,62442,62442,45972,17343,31828]],(-14),280532,2^60⟩),(⟨EasternCensus.owner82,false,#[#[249290,63032,32312,1635,1592,32312,63032,73383],#[(-73383),(-63032),(-32312),(-1592),(-1635),(-32312),(-63032),(-70932)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[187869,0,(-30720),(-61397),(-61397),(-30677),43,8782],#[0,8739,39459,70179,70179,45516,8782,(-1310)]],(-14),8782,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[129533,113149,95580,79196,30044,33953,17569,0],#[16384,0,(-17569),(-13660),(-30044),(-79196),(-95580),(-113149)]],(-14),16384,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-1299641),(-1283257),(-1266873),(-1191960),(-1225913),(-1209529),(-1193145),(-1176761)],#[(-32768),(-16384),0,16384,91484,57344,73728,90112]],(-14),(-1209529),2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank18:Tariff:=.one ⟨#[35,53],12,0⟩ 17
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.one ⟨#[53],5,7⟩ 26
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140354,256255,156328,447465,183296,496640,391146,599040,164864,3118080,155648,1100946,443370,988163,216627,1210633,443370,1394340,443374,443369,145408,4887552,443368,599871,784291,443367,443371,6974464,224867,443369,460778,279032,573440,6773760,32768,369774,443370,443371,32768,5152768,32768,980975,443374,307200,32768,7275520,183296,1097458,443371,443370,32768,4811776,522240,4963328,495722,443370,32768,8881152,32768,443371,1667162,443369],#[0,2842217,1932716,1550229,1550228,1965661,0,0,0,1552367,896938,602112,602112,896938,1550015,2882398,1929245,896981,360448,131072,131072,360448,896981,1955867,1551843,602112,131072,0,0,131072,602155,1550529,1552193,602112,131072,0,0,131072,602112,1550879,1929374,897112,360575,131072,131072,360448,897112,0,0,1552705,897157,602112,602112,897156,1568622,0,0,2880387,1946080,1552679,1552679,1952525,2878033,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank7,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank9,bank10,bank11,bank12,bank13,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank18,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank24,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank27,bank28,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank30,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3],#[5],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[3,6,18],#[19],#[4,5,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,20],#[],#[],#[],#[4,22],#[3,5,15],#[23],#[],#[],#[],#[5,25],#[3,17],#[4,26],#[],#[],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551611,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197858297,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9114863433332817470
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,44⟩,⟨1,1,0⟩),(4,⟨1,1,(-74)⟩,⟨1,1,2562⟩),(5,⟨1,1,350⟩,⟨1,1,(-188)⟩),(8,⟨1,1,424⟩,⟨1,1,(-2750)⟩)]
theorem extraOK:∀i s:Cell,(i=44 → s≠1 ∧ s≠2 ∧ s≠16 ∧ s≠40) → (i=17 → s≠2) → chart.extra i s=true:=by
 have blocked44:∀s:Cell,s≠1 ∧ s≠2 ∧ s≠16 ∧ s≠40 → chart.extra 44 s=true:=by decide +kernel
 have blocked17:∀s:Cell,s≠2 → chart.extra 17 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠44 → i≠17 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h44 h17
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq17:i=17
 · subst i; exact blocked17 s (h17 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq44 eq17) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m82,m82,m82,m82,m82,m82,m82,m82,m82,m82,m82,m2,m82,m82,m82,m82,m82,m57,m82,m82,m82,m82,m82,m4,m82,m82,m82,m82,m82,m5,m82,m82,m82,m82,m82,m7,m82,m82,m82,m82,m82,m9,m82,m82,m83,m82,m82,m10,m82,m82,m82,m82,m82,m8,m82,m50,m82,m82,m82,m12,m82,m82,m82,m82]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 44 #[0,(-154),(-308),(-462),(-616),(-770),(-924),(-1078),(-1232),(-1386),(-1540),(-1694),(-1848),(-2002)]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers5,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-74) #[0,259,518,777,1036,1295,1554,1813,2072,2331,2590]) (.straight 1 2562 #[0,(-8967),(-17934),(-26901),(-35868),(-44835),(-53802),(-62769),(-71736),(-80703),(-89670)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 350 #[0,(-1225),(-2450),(-3675),(-4900),(-6125),(-7350),(-8575),(-9800),(-11025),(-12250)]) (.straight 1 (-188) #[0,658,1316,1974,2632,3290,3948,4606,5264,5922,6580]) rfl rfl rfl EasternCensus.covers23,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers35,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 424 #[0,(-1484),(-2968),(-4452),(-5936),(-7420)]) (.straight 1 (-2750) #[0,9625,19250,28875,38500,48125]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[0,24576,32768,57344,65536,106496,131072,139264,163840,172032,212992,237568,245760,270336,278528]) (.tiny #[163840,155648,147456,139264,114688,98304,90112,81920,73728,65536,49152,32768,16384,8192,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[63378,(-86),(-43),(-12374),(-12331),(-12331),(-12331),(-12331),(-12288),(-12288),(-12288),(-12245),43,86,12374]) (.straight 1 0 #[0,60936,(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
BoundBooks.ordinary 18 bank18,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[259518,220757,220800,221057,221100,220930,220930,221186,221229,221486,221486,221359,221359,221615,221872]) (.tiny #[127,0,(-127),(-127),0,0,(-127),(-127),(-127),(-127),(-127),(-127),(-127),(-127),(-127)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples4.2.1 axisTuples4.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart95ead92d47
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68dfe58455
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-7),(-5),(-3),(-1),1,3,5,7]),(-95),508,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[7,5,3,1,(-1),(-3),(-5),(-7)]),(-105),504,2^60⟩),(⟨EasternCensus.owner13,false,(Array.replicate 10 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-76),(-6144),2^60⟩,⟨EasternCensus.owner13,true,(Array.replicate 10 #[(-7182),(-5130),(-3078),(-1026),1026,3078,5130,7182]),(-72),2048,2^60⟩)),((⟨EasternCensus.owner23,false,(Array.replicate 10 #[(-1001),(-715),(-429),(-143),143,429,715,1001]),(-70),0,2^60⟩,⟨EasternCensus.owner23,true,(Array.replicate 10 #[1330,950,570,190,(-190),(-570),(-950),(-1330)]),(-70),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-10269),(-4125),(-2077),1967,(-3077),(-2058),0,6144],#[(-14374),(-8230),(-6173),(-4115),(-2058),0,1019,2038],#[(-953828),(-951770),(-945626),(-943569),(-941521),(-939473),(-939454),(-941502)]],(-18),(-957953),2^60⟩,⟨EasternCensus.owner34,true,#[#[398957,396877,396309,398925,398925,396309,398357,398357],#[(-398957),(-396342),(-396342),(-394294),(-396909),(-396909),(-394294),(-394861)],#[(-6144),(-6144),0,2048,0,(-2048),(-4096),(-2048)]],(-28),(-2648),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner37,false,(Array.replicate 7 #[(-35),(-25),(-15),(-5),5,15,25,35]),(-61),1591,2^60⟩,⟨EasternCensus.owner37,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-51),1536,2^60⟩),(⟨EasternCensus.owner44,false,(Array.replicate 5 #[(-8204),(-5860),(-3516),(-1172),1172,3516,5860,8204]),(-44),10548,2^60⟩,⟨EasternCensus.owner44,true,(Array.replicate 5 #[8512,6080,3648,1216,(-1216),(-3648),(-6080),(-8512)]),(-30),6080,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-35),(-25),(-15),(-5),5,15,25,35]),(-35),1496,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩),(⟨EasternCensus.owner57,false,(Array.replicate 4 #[5488,3920,2352,784,(-784),(-2352),(-3920),(-5488)]),(-28),0,2^60⟩,⟨EasternCensus.owner57,true,(Array.replicate 4 #[1330,950,570,190,(-190),(-570),(-950),(-1330)]),(-28),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-35),(-25),(-15),(-5),5,15,25,35]),(-35),2555,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-35),(-25),(-15),(-5),5,15,25,35]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩)),((⟨EasternCensus.owner65,false,#[#[(-202739),0,(-79859),(-36851),(-6131),63274,18445,12301],#[0,67584,122880,511398,427716,215040,221184,215040]],(-26),233485,2^60⟩,⟨EasternCensus.owner65,true,#[#[(-34683),32901,88197,187942,161925,180357,193746,199890],#[(-6144),0,13388,136612,195997,179276,209996,228428]],(-16),199889,2^60⟩),(⟨EasternCensus.owner67,false,#[#[17302,6590,8192,0,(-5573),2619,13648,21840],#[(-586906),(-575877),(-567685),(-489870),(-565066),(-573258),(-571656),(-579848)]],(-14),(-565066),2^60⟩,⟨EasternCensus.owner67,true,#[#[15894,7702,1269,0,380,8572,11567,19759],#[(-8192),0,2995,11187,11567,10297,3865,(-4327)]],(-14),11566,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-64239),(-43585),(-31471),(-18012),0,8192,31471,39663],#[(-75056),(-51777),(-43585),25433,39769,0,20654,28846],#[(-31471),(-8192),0,72290,32768,46858,64239,72431]],(-28),37038,2^60⟩,⟨EasternCensus.owner68,true,#[#[53749,45557,26874,18682,0,(-18682),(-26874),73399],#[35066,26874,8192,0,(-18682),(-37365),(-45557),(-64239)],#[8192,0,(-18682),(-26874),(-45557),(-64239),(-72431),(-91113)]],(-14),(-2299),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-4083),(-4081),(-4067),(-4048),(-4039),(-4039),8259,(-4010)],#[59556,(-57),(-38),0,(-15),(-13),0,13],#[(-44),(-42),(-29),(-15),0,0,10,6494]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[2351,(-59612),(-59612),(-59612),(-59612),(-59612),(-59612),0],#[452139,431116,431116,431116,449775,431116,431116,449770]],(-21),375600,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-75491),(-50915),(-34412),0,(-22124),(-34412),(-58988),(-95852)],#[(-41079),(-24576),0,12288,12288,0,(-24576),(-61440)]],(-7),(-61667),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,61440,115103,117340,68170,55882,31306],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-30134)]],(-21),45130,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-470557),(-470548),(-470538),(-470500),(-470509),(-470500),(-470500),(-470471)],#[465901,465901,465911,478241,465949,465949,465959,465978],#[(-57),(-48),(-19),1745,(-10),0,19,6480]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[10,0,0,0,0,(-10),0,219350],#[0,(-10),(-10),(-10),(-10),(-19),(-19),24476],#[(-828),0,(-1419),(-1419),(-1419),(-1419),(-1428),(-1428)]],(-21),3169,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner73,false,#[#[(-521436),(-472284),(-439516),(-387416),(-385838),(-436713),(-453097),(-485865)],#[(-35572),13580,46348,263542,262778,46348,13580,0]],(-21),(-421085),2^60⟩,⟨EasternCensus.owner73,true,#[#[(-76546),(-49152),(-16384),0,0,(-14108),(-30492),(-63260)],#[(-98304),(-49152),(-16384),204437,0,71211,(-49152),(-63260)]],(-21),(-61212),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-80199),(-41336),(-14368),0,284,(-24576),(-49152),(-73728)],#[(-162441),(-123645),(-99069),0,(-123645),(-148221),(-172797),(-156037)]],(-19),(-169725),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-85471),(-81365),(-32213),(-7637),(-7637),(-21932),(-46508),(-88119)],#[(-690640),(-616912),(-567760),(-543184),(-462961),(-567760),(-609370),(-623666)]],(-21),(-628231),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[308775,298535,308775,298535,298820,309060,312879,315259],#[(-4436),(-4105),(-286),9954,10240,0,10240,0]],(-14),308774,2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),(-2376),(-12616),(-12618),(-2378),(-2389),(-2661)],#[(-127180),(-127453),(-127464),(-117224),(-117226),(-127466),(-119602),(-129842)]],(-14),(-129842),2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,(-286903),(-309422),(-301278),(-301278),(-309422),(-280740),(-309422)],#[69749,(-14393),8154,0,(-10),8179,(-14384),76299]],(-14),(-301288),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-567319),(-544791),(-567319),(-559175),(-559175),(-567319),(-538647),(-516119)],#[516119,544791,567319,559175,559175,567319,544791,628973]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[36787,16307,832,9066,7028,0,20480,40960],#[(-273521),(-253041),(-232561),(-192322),(-241627),(-233393),(-248867),(-269347)]],(-14),(-232561),2^60⟩,⟨EasternCensus.owner77,true,#[#[467476,444343,419477,439727,439727,427912,449044,469524],#[(-50047),(-28914),(-8434),27554,(-20249),0,10253,(-45345)]],(-14),419477,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-26),(-5056),7232,(-5056),(-4770),7518,0,12288],#[(-4770),7518,0,12288,12574,286,12574,7543]],(-14),7517,2^60⟩,⟨EasternCensus.owner78,true,#[#[277991,277039,277043,264755,264753,277041,265338,275329],#[(-155114),(-145122),(-156826),(-140034),(-142467),(-156828),(-156824),(-157775)]],(-14),120215,2^60⟩)),((⟨EasternCensus.owner81,false,#[#[207012,(-10),(-28682),(-45085),(-45094),(-28672),0,28672],#[(-28672),0,28672,45094,45085,28682,10,16965]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[34631,45085,16432,0,0,16426,45085,252147],#[432636,419825,448484,464910,464910,448478,419825,430279]],(-14),464910,2^60⟩),(⟨EasternCensus.owner82,false,#[#[168274,(-14172),(-44892),(-69506),(-69515),(-44882),(-14162),0],#[(-14162),0,30720,55353,55344,30764,10,(-7611)]],(-14),(-14162),2^60⟩,⟨EasternCensus.owner82,true,#[#[905636,720793,690073,665450,665450,696170,720793,732559],#[(-36389),(-24624),0,30720,30720,6096,(-24624),(-38746)]],(-14),696169,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[(-393713),(-405957),(-422341),(-438725),(-455109),(-471493),(-491149),(-501636)],#[(-497803),(-508289),(-524673),(-544330),(-560714),(-577098),(-593482),(-605726)]],(-14),(-999439),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-85621),(-69237),(-52853),(-65536),(-16384),0,18142,34526],#[0,18142,34526,111094,100062,87379,103763,120147]],(-14),34526,2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,(-694682),(-700233),(-714154),(-732586),(-720849),0,0,0,(-713114),(-610315),(-528352),(-528350),(-713114),(-714542),(-739281),(-749978),(-657818),(-393226),(-245739),(-245737),(-393220),(-713114),(-720849),(-712168),(-528369),(-245752),(-565658),11,(-245747),(-528359),(-712768),(-749978),(-528390),(-245764),(-584090),0,(-245758),(-528380),(-714532),(-708067),(-708062),(-392946),(-245773),(-245771),(-659236),(-714532),0,0,(-708067),(-610315),(-528399),(-528397),(-714532),(-696106),(-714532),0,(-517007),(-702268),(-708062),(-708062),(-696106),(-677674),0],#[0,(-53872),(-35440),0,152384,(-29278),0,0,0,178250,537048,0,750086,539096,(-23478),(-41910),(-35445),537048,1010138,1286648,(-97212),1012192,535009,0,0,0,1286625,(-109173),1663461,1288679,0,18432,0,0,1284566,1659352,(-165888),1286620,0,131180,(-10696),530894,(-36864),1280460,(-91120),1006032,528846,0,0,(-10696),(-18432),735671,737721,526779,180893,0,0,(-29128),(-10696),164841,(-17392),(-31313),(-36864),0],0,0,(-731546)⟩
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140292,256003,156362,874510,183311,500361,391185,608474,164879,3118080,155663,874511,850872,983364,151611,874521,(-287212),874515,874510,874510,(-723188),4887552,874511,874510,94214,1685374,196600,6974464,874511,874513,460817,296732,577161,6773760,32768,874511,443409,1925388,32768,5152768,32768,874513,874512,874511,32768,7275520,183311,874514,874511,874513,32768,874514,525961,4963328,500103,874512,32768,8881152,32768,466945,874512,874512],#[0,2857726,1937546,1546793,1546413,1943700,0,0,0,1547849,896980,602111,602111,896975,1546411,2886787,1935848,896994,360418,131072,131072,360418,896994,1958178,1548821,602120,131072,0,0,131072,602120,1548206,1549117,602111,131072,0,0,131072,602111,1546457,1931167,897030,360733,131072,131072,360448,897020,0,0,1552954,897040,602122,602122,897034,1564905,2868145,0,2874523,1935595,1552968,1552966,1941751,2868825,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank24,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank27,bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[4,5,8,10,20],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18410715276690587647,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351781438
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,2⟩,⟨1,1,(-2)⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,2052⟩),(5,⟨1,1,286⟩,⟨1,1,(-380)⟩),(7,⟨1,1,10⟩,⟨1,1,0⟩),(8,⟨1,1,2344⟩,⟨1,1,(-2432)⟩),(9,⟨1,1,10⟩,⟨1,1,0⟩),(10,⟨1,1,(-1568)⟩,⟨1,1,(-380)⟩),(11,⟨1,1,10⟩,⟨1,1,0⟩),(13,⟨1,1,10⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=53 → s≠55) → chart.extra i s=true:=by
 have blocked53:∀s:Cell,s≠55 → chart.extra 53 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠53 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h53
 by_cases eq53:i=53
 · subst i; exact blocked53 s (h53 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq53) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m84,m84,m84,m84,m84,m84,m84,m84,m84,m84,m84,m2,m84,m84,m84,m84,m84,m84,m84,m84,m84,m84,m84,m4,m84,m84,m84,m84,m84,m5,m84,m84,m84,m84,m84,m7,m84,m84,m84,m84,m84,m9,m84,m84,m84,m84,m84,m10,m84,m84,m84,m84,m84,m82,m84,m50,m84,m84,m84,m12,m84,m84,m84,m84]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 2 #[0,(-7),(-14),(-21),(-28),(-35),(-42),(-49),(-56),(-63),(-70),(-77),(-84),(-91),(-98)]) (.straight 1 (-2) #[0,7,14,21,28,35,42,49,56,63,70,77,84,91,98]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512,71680]) (.straight 1 2052 #[0,(-7182),(-14364),(-21546),(-28728),(-35910),(-43092),(-50274),(-57456),(-64638),(-71820)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 286 #[0,(-1001),(-2002),(-3003),(-4004),(-5005),(-6006),(-7007),(-8008),(-9009),(-10010)]) (.straight 1 (-380) #[0,1330,2660,3990,5320,6650,7980,9310,10640,11970,13300]) rfl rfl rfl EasternCensus.covers23,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-24643),(-18499),(-16451),(-14384),(-17451),(-16432),(-14374),(-8231),(-6173),(-4116),(-2058),(-1039),(-20),2038,8182]) (.tiny #[0,(-2080),(-2648),(-33),(-33),(-2648),(-600),(-600),2015,(-600),(-600),1448,1448,3496,3496]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 10 #[0,(-35),(-70),(-105),(-140),(-175),(-210),(-245)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers37,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 2344 #[0,(-8204),(-16408),(-24612),(-32816),(-41020)]) (.straight 1 (-2432) #[0,8512,17024,25536,34048,42560]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 10 #[0,(-35),(-70),(-105),(-140),(-175),(-210)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 (-1568) #[0,5488,10976,16464,21952]) (.straight 1 (-380) #[0,1330,2660,3990,5320]) rfl rfl rfl EasternCensus.covers57,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 10 #[0,(-35),(-70),(-105),(-140),(-175)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 10 #[0,(-35),(-70),(-105),(-140)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-139295),(-118641),(-107824),(-93068),(-75056),(-66864),(-43585),(-35393),(-18012),(-3922),8192,28846,37038,60317,68509]) (.tiny #[88815,80623,61940,53748,35066,16384,8192,(-10491),(-18683),(-37365),(-56047),(-64239),(-82921),(-91113),9160]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[55473,(-4140),(-4138),(-4124),(-4105),(-4096),(-4096),(-4081),(-4068),(-4054),(-4052),(-4039),(-4026),(-4010),(-3997)]) (.straight 1 0 #[0,0,(-59612),371504]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[(-4656),(-4656),(-4647),(-4637),(-4627),(-4608),(-4599),(-4599),(-4589),(-4560),(-4551),(-4551),(-4541),(-4522),(-4493)]) (.tiny #[10,0,(-10),(-10),(-10),(-10),(-20),(-20),(-20),(-20),(-29),(-29),(-19),24476,243826]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 axisTuples4.1.1.1 axisTuples4.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 axisTuples4.1.2.1 axisTuples4.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples4.2.1.1 axisTuples4.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 axisTuples4.2.2.1 axisTuples4.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 axisTuples5.1.1.1 axisTuples5.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 axisTuples5.1.2.1 axisTuples5.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
BoundBooks.ordinary 27 bank27,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 axisTuples5.2.1.1 axisTuples5.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 axisTuples5.2.2.1 axisTuples5.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples6.1 axisTuples6.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart68dfe58455
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart92e50b53a8
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart92e50b53a8.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart92e50b53a8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart92e50b53a8
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=1) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart92e50b53a8
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart72f48269eb
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart72f48269eb.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart72f48269eb
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart72f48269eb
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h18:q 17=2) (h45:q 44=58) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,17,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h18
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart72f48269eb
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc2f98e9811
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartc2f98e9811.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137606+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartc2f98e9811
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc2f98e9811
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h18:q 17=2) (h45:q 44=40) : original q≤550424:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,17,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h18
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137606 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartc2f98e9811
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart365e8652cc
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137571+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart365e8652cc.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137571+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart365e8652cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart365e8652cc
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h18:q 17=2) (h45:q 44=16) : original q≤550284:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,17,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h18
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137571 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart365e8652cc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharteaec9c1403
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharteaec9c1403.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharteaec9c1403
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharteaec9c1403
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h18:q 17=2) (omit45:q 44≠1 ∧ q 44≠16 ∧ q 44≠40 ∧ q 44≠58) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,17,23,29,35,41,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h18
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit45)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharteaec9c1403
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart69e2bdac71
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart69e2bdac71.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137606+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart69e2bdac71
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart69e2bdac71
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h8:q 7=3) (omit18:q 17≠2) : original q≤550424:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,15,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137606 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart69e2bdac71
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fad79c9b9
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart0fad79c9b9.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137604+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart0fad79c9b9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0fad79c9b9
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h8:q 7=24) (omit18:q 17≠2) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,15,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart0fad79c9b9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68b1041399
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart68b1041399.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137586+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart68b1041399
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68b1041399
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h35:q 34=3) (h8:q 7=4) (omit18:q 17≠2) : original q≤550344:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,15,23,29,34,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137586 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart68b1041399
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4e47970d13
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart4e47970d13.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137613+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4e47970d13
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4e47970d13
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h35:q 34=3) (omit18:q 17≠2) (omit8:q 7≠3 ∧ q 7≠4 ∧ q 7≠24) : original q≤550452:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,15,23,29,34,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit8)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137613 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart4e47970d13
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf11f56e189
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartf11f56e189.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137586+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartf11f56e189
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf11f56e189
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h9:q 8=22) (omit18:q 17≠2) (omit8:q 7≠3 ∧ q 7≠24) (omit35:q 34≠3) : original q≤550344:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({8,11,15,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h9
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit8) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137586 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartf11f56e189
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte4da148008
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137586+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharte4da148008.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137586+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharte4da148008
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte4da148008
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (h8:q 7=4) (omit18:q 17≠2) (omit35:q 34≠3) (omit9:q 8≠22) : original q≤550344:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,15,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit9)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137586 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharte4da148008
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcba034812d
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartcba034812d.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137613+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartcba034812d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartcba034812d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (h16:q 15=58) (omit18:q 17≠2) (omit8:q 7≠3 ∧ q 7≠4 ∧ q 7≠24) (omit35:q 34≠3) (omit9:q 8≠22) : original q≤550452:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,15,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h16
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit8) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit9)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137613 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartcba034812d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte414f51283
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharte414f51283.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharte414f51283
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharte414f51283
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=40) (omit18:q 17≠2) (omit16:q 15≠58) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit16)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharte414f51283
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta9f0d89783
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharta9f0d89783.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137600+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharta9f0d89783
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta9f0d89783
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=16) (h20:q 19=23) (omit18:q 17≠2) : original q≤550400:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,19,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h20
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137600 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharta9f0d89783
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartac07119b4d
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137589+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartac07119b4d.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137589+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartac07119b4d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartac07119b4d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=16) (omit18:q 17≠2) (omit20:q 19≠23) : original q≤550356:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18) (fun hi=>by subst i; exact omit20)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137589 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartac07119b4d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5234f0b0d9
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart5234f0b0d9.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137602+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart5234f0b0d9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5234f0b0d9
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (h45:q 44=2) (omit18:q 17≠2) : original q≤550408:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,44,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137602 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart5234f0b0d9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart95ead92d47
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart95ead92d47.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart95ead92d47
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart95ead92d47
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (h54:q 53=55) (omit45:q 44≠1 ∧ q 44≠2 ∧ q 44≠16 ∧ q 44≠40) (omit18:q 17≠2) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,53,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h54
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit18)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart95ead92d47
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68dfe58455
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart68dfe58455.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart68dfe58455
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart68dfe58455
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=8) (h56:q 55=6) (omit54:q 53≠55) : original q≤550468:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit54)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart68dfe58455
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch1aa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=1):original q≤550468:=by
 exact le_trans (ActualChart92e50b53a8.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (p45:q 44=58):original q≤550468:=by
 exact le_trans (ActualChart72f48269eb.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1ababa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (p45:q 44=40):original q≤550468:=by
 exact le_trans (ActualChartc2f98e9811.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1ababba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (p45:q 44=16):original q≤550468:=by
 exact le_trans (ActualChart365e8652cc.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1ababbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (o45:q 44≠1 ∧ q 44≠16 ∧ q 44≠40 ∧ q 44≠58):original q≤550468:=by
 exact le_trans (ActualCharteaec9c1403.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch1ababb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (o45:q 44≠1 ∧ q 44≠40 ∧ q 44≠58):original q≤550468:=by
 by_cases e:q 44=16
 · exact pricedBranch1ababba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1ababbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch1abab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (o45:q 44≠1 ∧ q 44≠58):original q≤550468:=by
 by_cases e:q 44=40
 · exact pricedBranch1ababa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1ababb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch1aba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p18:q 17=2) (o45:q 44≠1):original q≤550468:=by
 by_cases e:q 44=58
 · exact pricedBranch1abaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch1abbaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p8:q 7=3) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualChart69e2bdac71.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbaaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p8:q 7=24) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualChart0fad79c9b9.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbaabbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p35:q 34=3) (p8:q 7=4) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualChart68b1041399.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbaabbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p35:q 34=3) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠4 ∧ q 7≠24):original q≤550468:=by
 exact le_trans (ActualChart4e47970d13.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch1abbaabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p35:q 34=3) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠24):original q≤550468:=by
 by_cases e:q 7=4
 · exact pricedBranch1abbaabbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbaabbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch1abbaabbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p9:q 8=22) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠24) (o35:q 34≠3):original q≤550468:=by
 exact le_trans (ActualChartf11f56e189.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)) (by decide)
private theorem pricedBranch1abbaabbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (p8:q 7=4) (o18:q 17≠2) (o35:q 34≠3) (o9:q 8≠22):original q≤550468:=by
 exact le_trans (ActualCharte4da148008.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbaabbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠4 ∧ q 7≠24) (o35:q 34≠3) (o9:q 8≠22):original q≤550468:=by
 exact le_trans (ActualChartcba034812d.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbaabbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠24) (o35:q 34≠3) (o9:q 8≠22):original q≤550468:=by
 by_cases e:q 7=4
 · exact pricedBranch1abbaabbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbaabbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega) (by omega)
private theorem pricedBranch1abbaabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠24) (o35:q 34≠3):original q≤550468:=by
 by_cases e:q 8=22
 · exact pricedBranch1abbaabbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
 · exact pricedBranch1abbaabbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega) (by omega)
private theorem pricedBranch1abbaabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2) (o8:q 7≠3 ∧ q 7≠24):original q≤550468:=by
 by_cases e:q 34=3
 · exact pricedBranch1abbaabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch1abbaabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch1abbaab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2) (o8:q 7≠3):original q≤550468:=by
 by_cases e:q 7=24
 · exact pricedBranch1abbaaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbaabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch1abbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (p16:q 15=58) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 7=3
 · exact pricedBranch1abbaaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbaab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch1abbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (o18:q 17≠2) (o16:q 15≠58):original q≤550468:=by
 exact le_trans (ActualCharte414f51283.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=40) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 15=58
 · exact pricedBranch1abbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch1abbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=16) (p20:q 19=23) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualCharta9f0d89783.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=16) (o18:q 17≠2) (o20:q 19≠23):original q≤550468:=by
 exact le_trans (ActualChartac07119b4d.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=16) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 19=23
 · exact pricedBranch1abbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch1abbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (p45:q 44=2) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualChart5234f0b0d9.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch1abbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (o45:q 44≠1 ∧ q 44≠2 ∧ q 44≠16 ∧ q 44≠40) (o18:q 17≠2):original q≤550468:=by
 exact le_trans (ActualChart95ead92d47.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)) (by decide)
private theorem pricedBranch1abbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (o45:q 44≠1 ∧ q 44≠16 ∧ q 44≠40) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 44=2
 · exact pricedBranch1abbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch1abbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (o45:q 44≠1 ∧ q 44≠40) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 44=16
 · exact pricedBranch1abbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch1abb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (o45:q 44≠1) (o18:q 17≠2):original q≤550468:=by
 by_cases e:q 44=40
 · exact pricedBranch1abba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch1ab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55) (o45:q 44≠1):original q≤550468:=by
 by_cases e:q 17=2
 · exact pricedBranch1aba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch1abb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch1a(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (p54:q 53=55):original q≤550468:=by
 by_cases e:q 44=1
 · exact pricedBranch1aa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch1ab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
private theorem pricedBranch1b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6) (o54:q 53≠55):original q≤550468:=by
 exact le_trans (ActualChart68dfe58455.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)) (by decide)
private theorem pricedBranch1(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8) (p56:q 55=6):original q≤550468:=by
 by_cases e:q 53=55
 · exact pricedBranch1a q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch1b q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
theorem upperWithPrinted56AtSixInTheOriginal42At8Room(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=8)(p56:q 55=6):original q≤550468:=pricedBranch1 q p60 p30 p48 p36 p24 p12 p42 p56
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.upperWithPrinted56AtSixInTheOriginal42At8Room
