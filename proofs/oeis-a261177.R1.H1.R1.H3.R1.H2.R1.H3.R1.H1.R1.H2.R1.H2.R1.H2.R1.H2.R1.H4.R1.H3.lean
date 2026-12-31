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
namespace OriginalBoard8.Tariffs.ActualChartf56986487d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{7,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,60,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,31,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner10,false,(Array.replicate 7 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-44),11264,2^60⟩,⟨EasternCensus.owner10,true,(Array.replicate 7 #[(-15358),(-10970),(-6582),(-2194),2194,6582,10970,15358]),(-58),17406,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-6678),(-4770),(-2862),(-954),954,2862,4770,6678]),(-48),(-954),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[11389,8135,4881,1627,(-1627),(-4881),(-8135),(-11389)]),(-38),17897,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[1468032,1465186,1462339,1459493,1461400,1453800,1450953,1448107],#[5693,2846,0,67005,(-5693),(-8539),(-11386),(-14232)],#[(-1464387),(-1465533),(-1463485),(-1465533),(-1471677),(-1481917),(-1492157),(-1506493)]],(-6),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[8009,0,(-6144),(-16018),(-22162),(-4980),(-38181),(-20998)],#[46007,39863,31854,23845,15835,7826,25009,(-8192)],#[16018,6144,0,(-6144),(-16018),(-24027),(-32037),(-26173)]],(-16),(-1),2^60⟩),(⟨EasternCensus.owner41,false,#[#[(-17829),(-15982),(-14135),(-5541),(-3694),(-1847),0,1847],#[(-12288),(-10441),(-8594),0,1847,3694,41106,7387],#[(-81158),(-79311),(-77464),0,(-61080),(-65176),(-27764),(-61483)]],(-26),(-73771),2^60⟩,⟨EasternCensus.owner41,true,#[#[(-81920),(-61440),(-49152),(-36864),34456,(-12288),0,12288],#[16384,28672,40960,61440,73728,77824,98304,110592],#[(-57344),(-45056),(-32768),(-12288),0,4096,24576,36864]],(-20),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner61,false,#[#[(-305722),(-301626),(-297530),(-296250),(-292154),(-259599),(-268858),(-279866)],#[(-29952),(-17664),(-13568),(-9472),(-8192),(-4096),0,(-4096)]],(-12),(-305722),2^60⟩,⟨EasternCensus.owner61,true,#[#[(-439),(-4096),0,12288,16384,20480,16384,4096],#[(-4096),0,12288,16384,20480,16823,20114,439]],(-10),16384,2^60⟩),(⟨EasternCensus.owner67,false,#[#[13720,0,44245,0,3078,47323,25015,33207],#[(-30129),47695,(-8192),0,15067,(-5114),3078,(-5114)]],(-14),3078,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-569426),(-561234),(-553042),(-536713),(-536055),(-511479),(-503287),(-509211)],#[(-1140605),(-1146530),(-1121954),(-1030464),(-1027209),(-1096774),(-1088582),(-1058801)]],(-14),(-1649817),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-32768),(-8192),0,57259,49152,57344,81920,90112],#[(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192],#[(-980834),(-956258),(-948066),(-923490),(-898914),(-890722),(-866146),(-857954)]],(-28),(-882530),2^60⟩,⟨EasternCensus.owner68,true,#[#[14531,0,(-18237),(-36474),(-51005),(-69242),(-87479),(-102010)],#[102010,83773,65536,51005,104027,14531,0,(-18237)],#[27045,(-10667),(-31013),0,(-63781),(-82018),(-96549),(-114786)]],(-14),(-8290),2^60⟩),(⟨EasternCensus.owner70,false,#[#[0,0,0,0,0,0,0,0],#[49152,0,0,1024,0,0,0,87522],#[8192,0,0,0,0,0,0,46562]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[162133,162133,162133,162133,162133,162133,162133,430629],#[24021,(-39595),(-39595),(-39595),(-39595),(-39595),(-39595),(-39595)],#[(-102955),(-126635),(-126635),(-126635),(-126635),(-126635),(-126635),(-106971)]],(-21),(-1),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-36864),0,24576,36864,36864,24576,0,16232],#[(-73728),(-36864),(-12288),0,53248,(-12288),(-36864),(-73728)]],(-7),(-35328),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110592),(-73728),(-36864),(-12288),0,0,0,12288],#[(-36864),0,24576,36864,49152,49152,49152,86016]],(-21),50688,2^60⟩),(⟨EasternCensus.owner72,false,#[#[205647,215211,205647,210429,215211,215211,215211,461452],#[0,(-34139),(-29358),(-11264),(-24576),(-24576),(-24576),38370],#[(-195243),(-190461),(-178859),(-185679),(-183771),(-185679),(-180898),(-156873)]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,36047],#[5925,0,0,0,0,0,0,0]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-682374),(-657798),(-640555),(-615979),(-614071),(-640555),(-618447),(-763435)],#[(-66395),66694,(-24576),94909,0,(-6882),10691,(-53205)]],(-7),(-679302),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),0,0,24576,24576,24576,13605,(-49152)],#[(-1273064),(-1273064),(-1228184),(-1248488),(-1127247),(-1215019),(-1248488),(-1205150)]],(-9),(-1245416),2^60⟩),(⟨EasternCensus.owner75,false,#[#[10240,0,10240,20480,10240,30720,40960,48610],#[(-715581),(-707931),(-687451),(-652635),(-687451),(-677211),(-666971),(-677211)]],(-14),(-666971),2^60⟩,⟨EasternCensus.owner75,true,#[#[(-277035),(-275407),(-272043),(-282283),(-282283),(-272043),(-261803),(-270811)],#[(-1231),(-10240),0,14629,10240,0,11806,4992]],(-14),(-272043),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[318123,48811,20139,11947,11947,20139,48811,356492],#[30037,(-42667),(-4779),(-11947),(-11947),(-4779),(-42667),68407]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,28672,0,(-8192),(-8192),0,22528,309455],#[88192,0,22528,30720,30720,37888,0,22528]],(-14),22528,2^60⟩),(⟨EasternCensus.owner77,false,#[#[11782,0,(-30141),(-14641),(-35121),(-35864),(-9539),10941],#[(-10941),15384,35864,79683,14641,30141,54266,(-11782)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-73152),(-84361),(-109339),(-99575),(-120055),(-99575),(-68087),(-35813)],#[(-51968),(-20480),0,38656,0,9765,(-10715),24119]],(-14),(-99575),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[11136,12288,0,12288,14946,27234,39522,49506],#[(-34560),(-24576),(-12288),0,2658,14946,2658,3810]],(-14),14946,2^60⟩,⟨EasternCensus.owner78,true,#[#[1298,(-12288),0,(-12288),(-12288),0,(-12288),(-4626)],#[(-706091),(-698429),(-710717),(-698429),(-696381),(-710717),(-698429),(-710717)]],(-14),(-710717),2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-502443),(-537801),(-519369),(-537801),(-519369),(-500937),(-482505),(-464073)],#[(-73728),(-55296),(-36864),(-18432),0,(-18432),0,(-18432)]],(-14),(-537801),2^60⟩,⟨EasternCensus.owner79,true,#[#[22784,17658,(-774),0,(-5602),12830,31262,28398],#[7168,(-36864),(-18432),0,180267,(-4827),(-23259),(-28386)]],(-14),(-5602),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[28672,57344,28672,0,0,28672,57344,291298],#[(-58368),(-57344),(-28672),0,0,(-28672),(-57344),(-19998)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[81371,91819,63147,34475,34475,63147,91819,298874],#[(-77355),(-91819),(-63147),(-34475),(-34475),(-63147),(-91819),(-81371)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[17950,30720,0,(-30720),(-30720),0,30720,56320],#[(-25600),0,30720,61440,61440,30720,0,12770]],(-14),30720,2^60⟩,⟨EasternCensus.owner82,true,#[#[75569,61440,30720,0,0,30720,61440,71552],#[(-71552),(-61440),(-30720),0,0,(-30720),(-61440),(-75569)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[28422,12038,28422,97304,0,12,(-16372),(-32756)],#[32756,16372,(-12),0,(-16384),(-28422),(-12038),(-28422)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-44062),(-24997),(-8613),53315,(-16384),0,19066,24265],#[(-32878),(-24997),(-8613),7771,54875,0,19066,39040]],(-14),(-8613),2^60⟩))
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
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,267410,163391,1941571,183296,2048000,392192,317784,164864,3118080,155648,2227200,317784,879179,317781,1279221,398507,3325952,317784,317781,157355,4887552,317784,614272,317781,1354546,288427,6974464,253952,1418742,461824,317781,2124800,6773760,32768,385024,444416,4849664,32768,5152768,32768,317784,317785,317781,32768,7275520,183296,1136524,317781,317783,32768,317785,533573,4963328,317782,317781,32768,8881152,32768,436224,317785,317785],#[0,2851428,1921462,1534976,1534976,1934626,2876004,0,0,0,896000,602112,602112,896000,1546824,0,1927296,896000,360448,131072,131072,360448,896000,1986315,1550464,602112,131072,0,0,131072,602112,0,1552372,602112,131072,0,0,131072,602112,1546448,1936098,896000,360448,131072,131072,360448,896000,0,0,1572572,896000,602112,602112,896000,1586176,2996428,0,2864618,0,1573346,0,1967469,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank28,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank30,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 3098054329018317950
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-6144)⟩,⟨1,1,4388⟩),(5,⟨1,1,1908⟩,⟨1,1,(-3254)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m115,m115,m115,m115,m115,m115,m115,m116,m115,m115,m115,m2,m115,m117,m115,m115,m115,m115,m115,m53,m115,m115,m115,m4,m115,m115,m115,m115,m115,m5,m115,m115,m115,m115,m1,m7,m115,m115,m115,m89,m115,m87,m115,m115,m115,m115,m115,m10,m115,m115,m115,m115,m115,m115,m115,m9,m115,m115,m115,m12,m115,m115,m115,m115]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-6144) #[0,21504,43008,64512,86016,107520,129024,150528]) (.straight 1 4388 #[0,(-15358),(-30716),(-46074),(-61432),(-76790),(-92148),(-107506)]) rfl rfl rfl EasternCensus.covers10,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1908 #[0,(-6678),(-13356),(-20034),(-26712),(-33390),(-40068),(-46746)]) (.straight 1 (-3254) #[0,11389,22778,34167,45556,56945,68334,79723]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[1473725,1470878,1468032,1465185,1462339,1459493,1456646,1453799,1450953,1448107,1445260,1442414,1439567,1436721,1433875]) (.tiny #[54016,46007,39863,29989,23844,15835,7826,(-183),(-8192),(-14336),(-24210),(-30355),(-13172),(-46373),(-29190)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-30117),(-28270),(-26423),(-24576),(-22729),(-14135),(-12288),(-10442),(-8595),(-6748),1846,3693,5540,7387,9234]) (.tiny #[(-65536),(-53248),(-40960),(-20480),(-8192),(-4096),16384,28672,40960,53248,65536,77824,90112,110592,122880]) rfl rfl rfl EasternCensus.covers41,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[(-147456),(-122880),(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192,32768,57344,65536,90112,98304]) (.tiny #[116541,98304,80067,65536,47299,29062,14531,(-3706),(-21943),(-36474),(-54711),(-72948),(-87479),(-105716),(-120247)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,162133,122538,(-4097)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[205647,171508,176289,171508,176289,181071,181071,181071,181071,185853,190635,190635,190635,253581,499822]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartf56986487d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart45245367e1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,31,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[2716,1940,1164,388,(-388),(-1164),(-1940),(-2716)]),(-58),(-776),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-9639),(-6885),(-4131),(-1377),1377,4131,6885,9639]),(-66),13064,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-48),0,2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[3297,2355,1413,471,(-471),(-1413),(-2355),(-3297)]),(-38),5181,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[5202,0,(-4261),(-10405),(-14666),(-19868),(-25070),5202],#[30273,26012,19868,15607,10405,5202,0,(-5202)],#[(-907437),(-911697),(-913745),(-919889),(-927305),(-933449),(-943689),(-958025)]],(-6),(-889782),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-41984),(-44032),(-50176),(-60416),(-60416),(-83968),(-86016),(-109568)],#[41984,32768,26624,16384,16384,0,(-9216),(-32768)],#[61440,51200,49152,43008,32768,18432,0,(-6144)]],(-16),(-23552),2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner61,false,#[#[0,4096,0,0,4096,8192,4096,0],#[(-4096),(-8192),(-4096),0,24576,(-4096),0,(-4096)]],(-12),0,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-9557),(-13653),(-12712),(-16808),(-4520),(-424),(-4520),0],#[(-9134),3154,7250,3154,4096,0,(-4096),(-16384)]],(-10),(-9558),2^60⟩),(⟨EasternCensus.owner67,false,#[#[156590,146609,154801,158897,143148,151340,159532,169513],#[(-8192),0,8192,16384,82556,4732,12924,4732]],(-14),159532,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-2307),0,8192,0,(-11982),6827,15019,22999],#[(-14807),(-6827),11982,91689,11982,0,31803,10499]],(-14),8192,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[8078,29594,37786,59302,80818,89010,110525,118717],#[0,21516,29708,51224,72739,80931,102447,110639],#[(-102447),(-80931),(-72739),(-51224),(-29708),(-21516),0,8192]],(-28),126909,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-15599),(-31199),(-46798),(-62397),(-86973),(-111549),(-127149),(-142748)],#[15599,0,(-15599),(-31199),(-55775),(-80351),(-95950),(-111549)],#[31199,15599,0,(-15599),(-40175),(-64751),(-72943),(-95950)]],(-14),(-103358),2^60⟩),(⟨EasternCensus.owner70,false,#[#[851085,851085,851085,851085,851085,851085,851085,901508],#[644237,644237,644237,650381,650381,644237,644237,694660],#[9463,0,0,12288,12288,0,0,9463]],(-21),1499418,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,6144,0,0,0,0],#[557197,557197,557197,557197,557197,557197,557197,560163]],(-21),561293,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-104754),(-70385),(-45809),39960,0,(-45809),(-70385),(-58333)],#[(-30838),3531,28107,40395,40395,28107,3531,0]],(-7),(-62823),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-347265),(-310401),(-273537),(-194442),(-236673),(-236673),(-248961),(-224385)],#[0,(-30288),(-5712),181872,210544,31152,18864,55728]],(-21),(-216273),2^60⟩),(⟨EasternCensus.owner72,false,#[#[823437,823437,823437,823437,823437,823437,823437,823437],#[25847,0,0,0,0,0,0,25847],#[489860,489860,489860,489860,489860,489860,489860,489860]],(-21),1317905,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[28672,0,0,0,0,0,0,0],#[2825,0,0,0,0,0,0,5791]],(-21),4608,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-24576),0,40960,65536,65536,40960,19750,(-13630)],#[(-176128),(-135168),(-110592),0,0,(-110592),(-30014),(-233472)]],(-7),(-107520),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-73728),(-24576),0,0,0,0,(-8804),(-70762)],#[(-505715),(-505715),(-505715),(-332412),(-332412),(-431987),(-456563),(-502749)]],(-9),(-502643),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-2684),0,10240,0,0,10240,0,10240],#[(-10240),0,(-10240),19209,0,(-10240),0,2684]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-2966),4928,7133,(-3107),(-16031),(-9589),(-10240),0],#[(-3672),6568,5916,12359,2119,(-10805),(-8600),0]],(-14),(-3673),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-2048),26624,(-2048),0,0,(-2048),26624,49152],#[(-51200),(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),(-2048),2^60⟩,⟨EasternCensus.owner76,true,#[#[861325,883853,861325,863373,863373,861325,889997,861325],#[49152,(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),861325,2^60⟩),(⟨EasternCensus.owner77,false,#[#[56732,18330,0,(-20480),(-20480),0,18330,56732],#[(-20480),0,18330,38810,38810,18330,0,(-20480)]],(-14),18330,2^60⟩,⟨EasternCensus.owner77,true,#[#[77212,37194,19805,0,942,21422,41902,62382],#[(-20480),0,20480,55194,55194,22096,4708,(-15772)]],(-14),41901,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-636),8710,41478,8710,0,12288,0,12288],#[(-3578),8710,(-3578),29967,0,(-12288),0,9345]],(-14),8709,2^60⟩,⟨EasternCensus.owner78,true,#[#[381575,393863,400384,388096,373124,385412,380963,393251],#[(-7839),4449,0,12288,2048,(-14972),(-8451),6591]],(-14),385412,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-5030),(-30288),(-11856),(-30288),(-45142),0,(-10538),7894],#[(-34604),(-16172),0,137216,111345,(-14854),3578,(-14854)]],(-14),(-26710),2^60⟩,⟨EasternCensus.owner79,true,#[#[185485,203917,207166,187690,169258,196730,215162,233594],#[(-29676),(-11244),92215,34659,16227,(-2205),0,18432]],(-14),203917,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[871424,866551,841975,809207,809207,837879,866551,871424],#[(-4873),0,28672,57344,57344,34816,0,(-4873)]],(-14),866551,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,918,(-27754),(-56426),(-56426),(-27754),918,198444],#[511117,539789,568461,597133,597133,574605,539789,540707]],(-14),540707,2^60⟩),(⟨EasternCensus.owner82,false,#[#[90889,61440,30720,0,0,30720,61440,228599],#[(-90889),(-61440),(-30720),0,0,(-30720),(-61440),(-90889)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[807159,783501,752781,722061,722061,752781,783501,810125],#[543885,570509,601229,631949,631949,601229,570509,546851]],(-14),1354010,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[140331,147652,74795,135113,57838,0,28915,(-39940)],#[180271,205318,140331,200186,74795,65536,49152,0]],(-14),140331,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-110741),(-94357),(-77973),(-94357),0,(-42231),(-714),15670],#[(-110027),(-68510),(-52126),19068,0,(-16384),0,16384]],(-14),(-94357),2^60⟩))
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
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,257129,157061,436059,183296,540816,397312,614283,164864,3118080,155648,2227200,1006734,1006737,1006733,1006735,1006733,3325952,966657,587884,1006733,4887552,471677,1006734,1006735,1389500,1006733,6974464,1006733,1394714,466944,1006733,2124800,6773760,32768,414720,449536,4849664,32768,5152768,32768,1006734,1471241,305152,32768,7275520,183296,1165518,1006733,1038924,32768,1011266,542944,4963328,1006733,1006733,32768,8881152,32768,1006733,1006734,1373654],#[0,2837299,1927433,1531127,1531127,1918975,2869247,0,0,0,890880,602112,602112,890880,1533339,0,1910785,890880,360448,131072,131072,360448,890880,1947035,1533953,602112,131072,0,0,131072,602112,0,1533953,602112,131072,0,0,131072,602112,1536918,1910783,890880,360448,131072,131072,360448,890880,0,0,1541844,890880,602112,602112,890880,1553089,2969175,0,2848251,0,1544051,1531130,1929922,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank20,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank24,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank28,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank30,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17293822569102704639,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4250975833625164926
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-776)⟩,⟨1,1,2754⟩),(5,⟨1,1,0⟩,⟨1,1,(-942)⟩),(8,⟨1,1,12288⟩,⟨1,1,4096⟩)]
theorem extraOK:∀i s:Cell,(i=7 → s≠60) → chart.extra i s=true:=by
 have blocked7:∀s:Cell,s≠60 → chart.extra 7 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠7 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h7
 by_cases eq7:i=7
 · subst i; exact blocked7 s (h7 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq7) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m118,m118,m118,m118,m118,m118,m118,m115,m118,m118,m118,m2,m118,m117,m118,m118,m118,m118,m118,m53,m118,m118,m118,m4,m118,m118,m118,m118,m118,m5,m118,m118,m118,m118,m1,m7,m118,m118,m118,m89,m118,m87,m118,m118,m118,m118,m118,m10,m118,m118,m118,m118,m118,m118,m118,m9,m118,m118,m118,m12,m118,m118,m118,m118]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-776) #[0,2716,5432,8148,10864,13580,16296,19012,21728]) (.straight 1 2754 #[0,(-9639),(-19278),(-28917),(-38556),(-48195),(-57834),(-67473),(-77112)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0]) (.straight 1 (-942) #[0,3297,6594,9891,13188,16485,19782,23079]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[35475,30273,25070,19868,15607,9463,5202,0,(-5203),(-10405),(-15607),(-19868),(-25070),(-30272),0]) (.tiny #[0,(-9216),(-15360),(-25600),(-27648),(-41984),(-51200),(-74752),(-76800),(-82944),(-93184),(-93184),(-116736),(-118784),(-142336)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[8078,29594,37786,59302,67494,89009,110525,118717,140233,148425,169941,191456,199648,221164,229356]) (.tiny #[0,(-15600),(-31199),(-46798),(-71374),(-95950),(-111550),(-127149),(-142748),(-167324),(-191900),(-207500),(-223099),(-238698),(-254297)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,851085,1495322,1495322]) (.straight 1 0 #[0,0,0,557197]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 0 #[0,823437,823437,1313297]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart45245367e1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd120482193
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,13,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-12551),(-8965),(-5379),(-1793),1793,5379,8965,12551]),(-66),16392,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-539),(-385),(-231),(-77),77,231,385,539]),(-46),(-231),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-52),159,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[340441,330775,326588,321488,310204,297591,287925,345664],#[(-340441),(-351725),(-364338),(-363959),(-373625),(-383290),(-392956),(-402622)],#[4187,0,(-6144),(-15810),(-25371),(-35611),(-49947),(-64283)]],(-6),(-31515),2^60⟩,⟨EasternCensus.owner34,true,#[#[28086,23391,18695,8843,(-2457),(-12310),(-22162),29557],#[30544,20692,15996,47145,0,(-9852),(-19704),(-29557)],#[(-901523),(-965660),(-969968),(-976112),(-986352),(-996204),(-1006056),(-1015909)]],(-16),(-969779),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-9562),(-6830),(-4098),(-1366),1366,4098,6830,9562]),(-37),2902,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-30198),(-21570),(-12942),(-4314),4314,12942,21570,30198]),(-40),47236,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-41454),(-29610),(-17766),(-5922),5922,17766,29610,41454]),(-33),(-16230),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[5229,3735,2241,747,(-747),(-2241),(-3735),(-5229)]),(-39),(-2199),2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-3120),976,5072,8550,12646,8550,4096,0],#[(-353360),(-357456),(-361910),(-357814),(-354336),(-350240),(-346144),(-350240)]],(-12),(-349264),2^60⟩,⟨EasternCensus.owner61,true,#[#[(-735),8752,44671,10789,11524,15620,11524,0],#[0,4096,4831,2772,12259,16355,12259,30557]],(-10),15620,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-539),(-385),(-231),(-77),77,231,385,539]),(-35),2483,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-35),2507,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-539),(-385),(-231),(-77),77,231,385,539]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[8192,0,8192,0,6427,14619,6427,11312],#[3307,138013,0,103675,14619,6427,86543,6427]],(-14),14619,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-10045),0,8192,0,735,8927,13023,9072],#[(-8337),(-12288),(-8192),0,735,(-7457),2588,10780]],(-14),735,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-46447),1770,(-158268),(-77135),0,(-100924),(-76348),(-68156)],#[(-54724),(-6507),(-21956),41415,27196,35388,59964,68156],#[(-506662),(-412942),(-473894),(-449318),(-424742),(-416550),(-391974),(-383782)]],(-28),(-506662),2^60⟩,⟨EasternCensus.owner68,true,#[#[53416,30804,22612,0,(-7872),(-30804),(-53416),(-76028)],#[30804,22612,0,(-22612),(-30804),(-53416),(-76028),(-84220)],#[8192,0,(-22612),(-43260),(-24933),(-76028),(-98640),(-106832)]],(-14),(-37032),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-471997),(-471997),(-471997),(-471512),(-471512),(-471536),(-471536),(-471536)],#[471997,471972,472457,472457,472457,472457,472433,472917],#[399862,384310,384795,384795,384795,384795,384771,404896]],(-21),389326,2^60⟩,⟨EasternCensus.owner70,true,#[#[1145109,1145109,1145521,1145731,1145731,1145707,1146353,1146353],#[(-622),(-622),(-646),848,0,(-24),186,622],#[15980,0,(-24),622,622,598,808,17450]],(-21),1149779,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-78208),(-53632),(-29056),0,4402,(-29056),(-53632),(-90496)],#[12288,36864,61440,73728,73728,61440,36864,0]],(-7),(-2944),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-120314),(-71162),(-34298),(-9722),2566,2566,0,(-12288)],#[(-61440),(-24576),0,142332,135445,0,(-2566),46586]],(-21),1536,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-162),5122,5122,5122,5122,5728,5728,5284],#[32077,0,0,5284,11864,162,767,37301],#[323684,328143,324290,324290,329574,329574,329574,327878]],(-21),334181,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-424676),(-424865),(-424025),(-424025),(-424025),(-423710),(-423710),(-395807)],#[446691,419450,419102,419607,419417,419417,420257,448161],#[(-315),0,0,0,840,840,840,1155]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-40405),(-47891),(-24576),0,0,(-21105),(-73728),(-55339)],#[(-40405),(-15829),7486,106234,0,(-24576),(-73728),(-147456)]],(-7),(-37333),2^60⟩,⟨EasternCensus.owner74,true,#[#[24576,24576,0,36024,24576,9836,(-14740),(-59970)],#[14740,0,24576,24576,0,0,(-24576),(-59346)]],(-9),27648,2^60⟩),(⟨EasternCensus.owner75,false,#[#[11124,(-10240),0,(-10240),0,32761,5034,15274],#[(-15274),(-5034),(-10240),0,10240,0,10240,0]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[257859,247619,275346,236349,236055,246295,244541,254781],#[3078,13318,11564,21804,21510,11270,10240,0]],(-14),257859,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[684019,715240,684019,684435,684435,684019,706073,683545],#[578654,499349,521403,520987,520987,521403,498875,582849]],(-14),1205422,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-8583),27016,0,(-1870),(-1030),0,22528,306610],#[58988,(-22528),0,1030,1870,8349,(-13945),8583]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[40960,20480,0,(-20480),0,(-460),20480,69548],#[0,20940,41420,40960,61440,40960,20480,0]],(-14),40960,2^60⟩,⟨EasternCensus.owner77,true,#[#[65543,20480,0,(-20480),(-20774),(-294),21223,52225],#[(-21223),294,20774,41254,40960,20480,0,(-20480)]],(-14),20480,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-4149),976,(-1018),(-13306),(-1018),11270,(-1018),0],#[(-209994),(-208976),(-221264),(-208976),(-196688),(-208976),(-210970),(-205845)]],(-14),(-209994),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-28718),(-35972),0,(-35972),(-36267),1995,(-36267),(-31796)],#[7817,12288,0,16893,14042,(-294),11994,4739]],(-14),(-23979),2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-25783),(-18432),0,(-18432),25308,5603,(-12829),5603],#[(-31386),(-12954),(-31386),69155,(-7351),(-25783),(-7351),0]],(-14),(-25783),2^60⟩,⟨EasternCensus.owner79,true,#[#[(-19608),(-1176),(-19608),(-74904),(-56472),(-1176),17256,(-1176)],#[(-73728),(-92160),(-36864),(-18432),0,(-18432),(-73728),(-24354)]],(-14),(-74904),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[0,7498,(-21174),(-45806),(-45806),(-21647),7025,4194],#[(-4194),(-7025),21647,45806,45806,21174,(-7498),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-674),0,(-28672),(-49754),(-46167),(-20089),10215,796],#[(-796),(-8583),27355,46167,49754,28672,0,674]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[236776,61913,33184,0,0,30720,61440,240970],#[(-21272),473,31193,61913,61913,31193,0,(-30720)]],(-14),61913,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-22270),(-51544),(-82264),(-78678),(-46038),(-13687),1470],#[(-53014),(-36226),129,27133,30720,0,(-29274),(-51544)]],(-14),(-51545),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[100410,84026,65416,49032,(-120),0,23321,(-34994)],#[34994,18610,0,120,(-16264),(-65416),(-81800),(-100410)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-93800),(-69186),(-52802),(-69186),3869,(-40998),(-16384),0],#[(-77416),(-52802),(-36418),(-24614),(-8230),(-24614),0,16384]],(-14),(-77416),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252919,155932,829843,205722,527992,1288192,615637,165148,3118080,155932,2227200,846560,861573,829846,829845,(-234789),3325952,946872,829842,829843,4887552,448091,567847,829839,1416044,154089,6974464,202618,1353428,462422,829843,2124800,6773760,32768,829844,445014,4849664,32768,5152768,32768,1006430,1478393,829843,32768,7275520,205722,829844,829843,829842,32768,829845,530581,4963328,829843,448479,32768,8881152,32768,463567,1580179,829846],#[0,2846905,1930855,1541841,1542681,1941637,2839481,0,0,0,894859,602376,605962,0,1547143,0,1916231,895368,359774,131072,131072,360092,896176,1948785,1542132,600456,131072,0,0,131072,609040,1543607,0,600456,131072,0,0,131072,611772,1550187,1927899,895368,360236,131072,131072,360554,896176,0,0,1547731,895628,601902,605489,895946,1555663,2992201,0,2880441,0,1547067,1546879,1945833,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975831477673086
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3586⟩),(5,⟨1,1,154⟩,⟨1,1,106⟩),(7,⟨1,1,2732⟩,⟨1,1,12288⟩),(8,⟨1,1,8628⟩,⟨1,1,4096⟩),(9,⟨1,1,11844⟩,⟨1,1,(-1494)⟩),(11,⟨1,1,154⟩,⟨1,1,106⟩),(13,⟨1,1,154⟩,⟨1,1,106⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m119,m119,m119,m119,m119,m119,m119,m119,m120,m119,m119,m2,m119,m117,m119,m119,m119,m119,m119,m53,m119,m119,m119,m4,m119,m119,m119,m119,m119,m5,m119,m119,m119,m119,m6,m7,m119,m119,m119,m89,m119,m87,m119,m119,m119,m119,m119,m10,m119,m119,m119,m119,m119,m119,m119,m9,m119,m119,m119,m12,m119,m119,m119,m119]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3586 #[0,(-12551),(-25102),(-37653),(-50204),(-62755),(-75306),(-87857),(-100408)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 154 #[0,(-539),(-1078),(-1617),(-2156),(-2695),(-3234),(-3773)]) (.straight 1 106 #[0,(-371),(-742),(-1113),(-1484),(-1855),(-2226),(-2597)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-11284),(-23897),(-33563),(-37750),(-42850),(-54134),(-66747),(-76413),(-76034),(-85700),(-95365),(-105031),(-114697),(-56958)]) (.tiny #[58630,48778,44082,39387,28086,18234,8382,(-1471),(-6166),(-12310),(-22162),(-32014),(-41867),(-51719),0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2732 #[0,(-9562),(-19124),(-28686),(-38248),(-47810)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8628 #[0,(-30198),(-60396),(-90594),(-120792)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 11844 #[0,(-41454),(-82908),(-124362),(-165816),(-207270)]) (.straight 1 (-1494) #[0,5229,10458,15687,20916,26145]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 154 #[0,(-539),(-1078),(-1617),(-2156),(-2695)]) (.straight 1 106 #[0,(-371),(-742),(-1113),(-1484),(-1855)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 154 #[0,(-539),(-1078),(-1617),(-2156)]) (.straight 1 106 #[0,(-371),(-742),(-1113),(-1484)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-101171),(-52954),(-212992),(-164775),(-180224),(-155648),(-131072),(-122880),(-98304),(-90112),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[84220,61608,53416,30804,8192,0,(-22612),(-45224),(-53416),(-76028),(-98640),(-106832),(-129444),(-152056),(-160248)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[0,(-25),(-25),(-25),460,460,436,436,436,920,921,897,897,897,1381]) (.tiny #[1144487,1144487,1144463,1144463,1144875,1145085,1145085,1145061,1145707,1145707,1145683,1145893,1146329,1146539,1146975]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[31915,(-162),(-162),5122,5122,0,605,5284,5284,5284,5889,5890,5446,6051,42585]) (.tiny #[22015,(-5226),(-5574),(-5763),(-5259),(-5448),(-5448),(-4608),(-4608),(-4608),(-4293),(-4293),(-3453),24450,52354]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartd120482193
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd467af0561
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,10,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-12579),(-8985),(-5391),(-1797),1797,5391,8985,12579]),(-66),16424,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1953),(-1395),(-837),(-279),279,837,1395,1953]),(-46),(-837),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-1386),(-990),(-594),(-198),198,594,990,1386]),(-52),594,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-32623),(-36575),(-40663),(-46807),(-11991),(-57040),(-60991),(-25962)],#[32623,18287,3951,0,(-3951),(-10233),(-14184),1921],#[0,182900,(-8040),136158,(-24424),(-38760),(-53096),(-67432)]],(-6),(-34664),2^60⟩,⟨EasternCensus.owner34,true,#[#[420297,416332,410188,405134,403004,396114,389970,384916],#[(-420297),(-425352),(-430406),(-369464),(-440515),(-445570),(-450624),(-456768)],#[113186,3965,0,(-6144),143014,(-16253),(-21307),(-26362)]],(-16),(-34423),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-9226),(-6590),(-3954),(-1318),1318,3954,6590,9226]),(-37),2854,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-14301),(-10215),(-6129),(-2043),2043,6129,10215,14301]),(-49),28095,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-32144),(-22960),(-13776),(-4592),4592,13776,22960,32144]),(-40),50016,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-18473),(-13195),(-7917),(-2639),2639,7917,13195,18473]),(-28),(-1182),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-43260),(-30900),(-18540),(-6180),6180,18540,30900,43260]),(-33),(-17076),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-30653),(-21895),(-13137),(-4379),4379,13137,21895,30653]),(-45),40947,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-10141),(-6045),(-10141),0,6577,0,(-6888),(-10984)],#[4096,0,(-6888),3253,7349,3253,7349,9641]],(-12),(-2792),2^60⟩,⟨EasternCensus.owner61,true,#[#[(-10721),(-9262),(-5166),(-1070),0,4096,0,(-11864)],#[0,4096,5166,9262,13358,14817,10721,49857]],(-10),4096,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[574,410,246,82,(-82),(-246),(-410),(-574)]),(-35),2478,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[574,410,246,82,(-82),(-246),(-410),(-574)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[34705,26513,11716,3524,19080,27272,19080,37457],#[29199,0,(-15556),0,8192,0,26156,(-22989)]],(-14),11716,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-43018),0,(-10250),(-18442),(-37852),0,(-5084),3108],#[(-632922),(-624730),(-600154),(-534475),(-600154),(-619564),(-589682),(-560435)]],(-14),(-629814),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-267044),(-242468),(-152695),(-198964),(-79377),(-166196),(-141620),(-133428)],#[(-696931),(-672355),(-664163),(-620659),(-604275),(-596083),(-571507),(-563315)],#[(-126271),(-75363),(-93503),(-49152),0,(-25423),(-847),7345]],(-28),(-823014),2^60⟩,⟨EasternCensus.owner68,true,#[#[113721,89628,214423,56860,32284,24092,0,(-8192)],#[81436,56860,48668,57564,0,(-24576),(-32768),(-56860)],#[106012,81436,73244,49152,81717,0,(-8192),(-32284)]],(-14),146488,2^60⟩),(⟨EasternCensus.owner70,false,#[#[1989,1908,(-245),1035,1035,954,872,(-1280)],#[55792,1035,2316,2316,2234,82,0,1280],#[422185,408388,409669,409669,409669,407434,407353,426717]],(-21),413519,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-496908),(-496908),(-499223),(-498433),(-498433),(-498514),(-497724),(-499958)],#[497443,495209,495127,495918,496489,493602,494393,494393],#[15021,816,735,1525,1525,(-791),0,16646]],(-21),(-1),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[49152,49152,61440,73728,73728,61440,36864,0],#[(-12288),0,12288,12288,12288,0,(-24576),25262]],(-7),62976,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-77670),(-97028),(-72452),(-60164),0,(-47876),(-47876),(-35588)],#[(-98304),(-61440),(-36864),(-24576),(-12288),(-12288),(-12288),0]],(-21),(-58628),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-1201),0,1201,1201,1201,2830,2830,0],#[18686,1628,1628,2830,16314,0,1628,2403],#[(-1628),0,0,0,3741,3741,2403,1438]],(-21),5809,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-6073),(-4608),(-3143),(-3143),(-3959),(-2494),(-1514),(-3633)],#[32275,490,490,15439,3420,0,1465,27551],#[(-2114),862,(-649),(-1465),0,1465,1465,(-490)]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-121870),(-97294),(-97294),(-72718),(-68218),(-97294),(-103907),(-137252)],#[(-28334),(-3758),(-3758),20818,78501,0,0,(-126638)]],(-7),(-97980),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24576),0,0,16627,16627,9830,(-14746),(-51549)],#[(-733375),(-740172),(-723545),(-723545),(-698969),(-677200),(-723545),(-772697)]],(-9),(-720473),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-1120),(-11360),(-10240),(-20480),(-10240),0,(-4698),5542],#[(-10240),0,(-4698),5542,15782,5542,6662,(-3578)]],(-14),(-4698),2^60⟩,⟨EasternCensus.owner75,true,#[#[21816,11576,12206,1966,0,10240,11239,21479],#[(-156181),(-145941),(-144942),(-134702),(-136668),(-146908),(-146278),(-156518)]],(-14),(-134702),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[298109,17650,(-2048),0,0,(-2048),20480,302905],#[(-43008),(-20480),4282,0,0,2048,(-17650),(-40178)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[709259,731787,712353,714401,714137,712353,734881,1015114],#[59261,(-20480),2048,264,0,2475,(-17386),60885]],(-14),714401,2^60⟩),(⟨EasternCensus.owner77,false,#[#[4756,(-15724),3910,6730,13307,0,(-18517),8481],#[0,20480,1963,(-11344),(-4767),(-1946),17687,(-2793)]],(-14),1963,2^60⟩,⟨EasternCensus.owner77,true,#[#[2664,(-17816),1676,(-18804),1676,0,(-18517),2547],#[0,20480,1963,288,20768,288,19780,(-700)]],(-14),1963,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[260448,264117,253059,242533,254821,267109,254821,267109],#[(-17403),(-5115),(-17403),(-5115),7173,(-3352),(-14410),0]],(-14),249706,2^60⟩,⟨EasternCensus.owner78,true,#[#[2385,(-6409),(-3731),(-16019),(-17985),(-5697),(-12288),0],#[(-173173),(-160885),(-167475),(-153139),(-155105),(-169441),(-166763),(-175557)]],(-14),(-173173),2^60⟩),(⟨EasternCensus.owner79,false,#[#[19351,919,0,(-18432),(-23656),(-34217),(-52649),(-22969)],#[0,18432,0,(-10562),144797,(-34217),(-35136),(-53568)]],(-14),(-34218),2^60⟩,⟨EasternCensus.owner79,true,#[#[54708,73140,91754,(-588),17844,36276,54708,36276],#[18432,0,18432,36864,55296,36864,(-18432),0]],(-14),54708,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[28672,0,(-28672),(-53836),(-51200),(-25842),2830,(-1940)],#[1940,(-2830),30906,51200,53836,28672,0,(-28672)]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[256457,51200,22528,264,0,28257,56929,258081],#[(-85601),(-56929),(-21875),0,(-264),(-22528),(-51200),(-46656)]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[(-165566),(-342368),(-363664),(-400714),(-400714),(-370258),(-339538),(-160770)],#[319732,339538,372228,400714,400714,369994,342368,324528]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-20032),(-47822),(-78115),(-78379),(-47659),(-16939),1624],#[(-1624),16939,47659,78379,78115,47822,20032,0]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[147337,130953,98304,81920,65536,16384,0,(-29569)],#[144257,127873,98304,81920,32768,16384,0,(-32649)]],(-14),114688,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-39546),(-16384),0,49152,95715,54957,71341,98430],#[(-624924),(-608540),(-592156),(-602735),(-553583),(-537199),(-514037),(-497653)]],(-14),(-537199),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,260659,156685,857763,192985,535731,1288192,599892,165900,3118080,156684,2227200,857766,857765,(-341831),857765,183775,3325952,857763,588583,857761,4887552,416232,857764,857765,1387807,200494,6974464,(-193628),857767,467329,857763,2124800,6773760,32768,416977,449921,4849664,32768,5152768,32768,857771,857768,313134,32768,7275520,192985,1168918,857763,857770,32768,1847443,534382,4963328,507760,410392,32768,8881152,32768,857763,857767,857767],#[0,2829415,1928975,1537149,1538612,1937308,2878653,0,0,0,0,598490,598226,890251,1544058,0,1912321,893138,359658,131072,131072,359168,892322,1964247,1538128,598226,131072,0,0,131072,601320,1539753,0,598227,131072,0,0,131072,603956,1546889,1920228,890905,359658,131072,131072,360842,890088,0,0,1543505,890741,601320,601056,890251,1552289,2991519,0,2836077,0,1543809,1541681,1943971,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975831477680254
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3594⟩),(5,⟨1,1,558⟩,⟨1,1,396⟩),(7,⟨1,1,2636⟩,⟨1,1,4086⟩),(8,⟨1,1,9184⟩,⟨1,1,5278⟩),(9,⟨1,1,12360⟩,⟨1,1,8758⟩),(11,⟨1,1,0⟩,⟨1,1,(-164)⟩),(13,⟨1,1,0⟩,⟨1,1,(-164)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m121,m121,m121,m121,m121,m121,m121,m121,m122,m121,m121,m2,m121,m117,m121,m121,m121,m121,m121,m53,m121,m121,m121,m4,m121,m121,m121,m121,m121,m5,m121,m121,m121,m121,m6,m7,m121,m121,m121,m89,m121,m87,m121,m121,m121,m121,m121,m10,m121,m121,m121,m121,m121,m121,m121,m9,m121,m121,m121,m12,m121,m121,m121,m121]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3594 #[0,(-12579),(-25158),(-37737),(-50316),(-62895),(-75474),(-88053),(-100632)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 558 #[0,(-1953),(-3906),(-5859),(-7812),(-9765),(-11718),(-13671)]) (.straight 1 396 #[0,(-1386),(-2772),(-4158),(-5544),(-6930),(-8316),(-9702)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-14336),(-28672),(-32624),(-36712),(-42856),(-46808),(-53089),(-57040),(-60991),(-67273),(-71224),(-75175),(-59070),(-24041)]) (.tiny #[0,(-5055),(-10109),(-15164),(-20218),(-25273),(-30327),(-36471),(-40436),(-46580),(-51634),(-55600),(-60654),(-66798),(-71852)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2636 #[0,(-9226),(-18452),(-27678),(-36904),(-46130)]) (.straight 1 4086 #[0,(-14301),(-28602),(-42903),(-57204),(-71505)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9184 #[0,(-32144),(-64288),(-96432),(-128576)]) (.straight 1 5278 #[0,(-18473),(-36946),(-55419),(-73892)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12360 #[0,(-43260),(-86520),(-129780),(-173040),(-216300)]) (.straight 1 8758 #[0,(-30653),(-61306),(-91959),(-122612),(-153265)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 0 #[0,0,0,0,0,0]) (.straight 1 (-164) #[0,574,1148,1722,2296,2870]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,0,0]) (.straight 1 (-164) #[0,574,1148,1722,2296]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-963975),(-939399),(-931207),(-906631),(-871319),(-863127),(-838551),(-830359),(-805783),(-797591),(-762279),(-737703),(-729511),(-704935),(-696743)]) (.tiny #[195157,170581,146488,138296,113720,89144,65052,56860,32284,7708,(-484),(-24576),(-32768),(-56860),(-65052)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[57781,3024,2943,790,2070,2070,1989,(-163),(-245),1035,1035,954,(-1198),(-1280),0]) (.tiny #[535,(-1699),(-1781),(-4014),(-4096),(-3306),(-3306),(-5621),(-4831),(-4831),(-4912),(-4122),(-6356),(-5565),(-5565)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[17485,427,427,1628,2829,(-1201),0,1201,1201,1201,2829,2830,0,1628,2403]) (.tiny #[26202,(-5583),(-5583),(-4118),(-2653),(-6073),(-4608),(-3143),(-3143),(-3959),(-2494),(-1514),(-3633),(-2168),23918]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartd467af0561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4af737fe42
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,17,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-12663),(-9045),(-5427),(-1809),1809,5427,9045,12663]),(-66),16520,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-2184),(-1560),(-936),(-312),312,936,1560,2184]),(-46),(-936),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-994),(-710),(-426),(-142),142,426,710,994]),(-52),426,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[24576,20480,18432,12288,16255,8128,0,(-6144)],#[(-10240),(-14336),(-20480),(-22528),(-18561),(-24705),(-32832),(-40960)],#[0,(-2048),(-4096),12288,(-2177),(-22528),(-32768),(-47104)]],(-6),0,2^60⟩,⟨EasternCensus.owner34,true,#[#[156263,154215,148071,141935,143335,117351,98919,92775],#[(-29287),(-31335),(-37479),(-43623),(-8451),(-68199),(-86631),(-92775)],#[70722,24576,22528,16384,10240,0,(-6144),(-3386)]],(-16),88064,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-10206),(-7290),(-4374),(-1458),1458,4374,7290,10206]),(-37),2994,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-15302),(-10930),(-6558),(-2186),2186,6558,10930,15302]),(-49),29954,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-35014),(-25010),(-15006),(-5002),5002,15006,25010,35014]),(-40),54116,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-16597),(-11855),(-7113),(-2371),2371,7113,11855,16597]),(-28),(-646),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-9891),(-7065),(-4239),(-1413),1413,4239,7065,9891]),(-31),(-5529),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-33089),(-23635),(-14181),(-4727),4727,14181,23635,33089]),(-47),53533,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[0,4096,8192,10644,14740,10644,6393,2297],#[(-6393),(-10489),(-14740),(-10644),(-8192),(-4096),0,(-4096)]],(-12),0,2^60⟩,⟨EasternCensus.owner61,true,#[#[583458,587554,591650,593082,594198,598294,594198,581910],#[(-14836),(-10740),(-9624),(-8192),(-4096),0,(-4096),(-16384)]],(-10),583458,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-413),(-295),(-177),(-59),59,177,295,413]),(-35),2501,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[777,555,333,111,(-111),(-333),(-555),(-777)]),(-35),2449,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-413),(-295),(-177),(-59),59,177,295,413]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[777,555,333,111,(-111),(-333),(-555),(-777)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[362682,354490,346298,338106,346298,354490,346298,364979],#[(-8192),0,(-8192),0,34692,0,(-8192),(-16384)]],(-14),346298,2^60⟩,⟨EasternCensus.owner67,true,#[#[9699,0,8192,0,1116,9308,13404,22025],#[(-302),(-13404),(-9308),(-1116),0,(-8192),0,(-8192)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-51043),0,(-56993),(-5950),(-24225),(-32417),(-20092),(-11900)],#[(-51043),0,(-18275),(-5950),2242,10434,18626,26818],#[(-181182),(-147858),(-160665),(-152473),(-144281),(-136089),(-111513),(-103321)]],(-28),(-166264),2^60⟩,⟨EasternCensus.owner68,true,#[#[324784,311806,303614,279038,271492,229886,221694,197118],#[(-69452),(-94028),(-102220),(-115198),(-139774),(-175948),(-177929),(-197118)],#[40960,16384,8192,0,(-24576),(-65536),(-73728),(-86706)]],(-14),152242,2^60⟩),(⟨EasternCensus.owner70,false,#[#[1050161,1051748,1048262,1049849,1049849,1049798,1049747,1047899],#[52130,(-1536),51,51,0,(-1848),(-1899),(-312)],#[13777,0,1587,1587,8379,(-312),(-363),21025]],(-21),1052046,2^60⟩,⟨EasternCensus.owner70,true,#[#[1133,1133,(-1054),(-488),(-488),(-539),(-2109),(-2109)],#[56812,1106,1054,2692,2692,(-567),0,0],#[770412,755666,755615,756182,756994,753994,754560,770848]],(-21),758656,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[0,12288,24576,36864,36864,24576,0,18191],#[0,12288,24576,36864,36864,24576,0,(-20721)]],(-7),38400,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-122880),(-86016),(-61440),19237,(-24576),(-24576),(-24576),0],#[(-98304),(-61440),(-36864),(-12288),132138,0,0,24576]],(-21),(-23040),2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-793191),(-796013),(-794336),(-794336),(-794336),(-792596),(-792596),(-795418)],#[821158,790873,790873,804056,792550,789728,791467,827819],#[(-1740),2147,0,0,1677,1677,(-1145),4921]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[1810285,1811684,1813084,1813084,1811384,1812783,1814183,1810720],#[19143,301,(-1400),0,1400,(-2063),(-663),19578],#[695199,701453,696598,694898,696298,697698,697698,695635]],(-21),2510526,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[234654,299229,250755,275331,279208,250755,298011,220910],#[33052,57628,57628,157860,73728,49152,0,118]],(-7),311454,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-24170),(-54860),1894,7120,7120,0,(-63829),(-54342)],#[8969,(-37403),30254,115015,24576,0,(-30689),(-79841)]],(-9),(-27212),2^60⟩),(⟨EasternCensus.owner75,false,#[#[3825,(-20164),(-10784),(-15213),(-6492),3748,0,10240],#[(-20164),(-9924),(-13673),(-3433),5289,860,10240,0]],(-14),(-9925),2^60⟩,⟨EasternCensus.owner75,true,#[#[20058,9818,10240,0,1034,11274,9754,19994],#[199879,210119,208599,218839,219872,209632,210054,199814]],(-14),219872,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,24953,0,5187,5187,595,23123,595],#[(-595),(-23123),1899,(-5187),(-5187),0,(-22528),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-898632),(-876104),(-898632),(-894039),(-894039),(-898632),(-876104),(-898632)],#[898632,876104,899636,894039,894039,898972,876104,956822]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[24950,0,18852,21945,28113,15083,(-2522),27247],#[95798,116278,98672,107582,91811,94903,113755,93275]],(-14),113755,2^60⟩,⟨EasternCensus.owner77,true,#[#[736972,757452,774049,753569,774049,772535,754930,775410],#[(-38438),(-17958),(-35563),(-37076),(-16596),(-37076),(-20480),0]],(-14),736972,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-2447),9841,0,(-12288),0,12288,0,10060],#[0,10060,(-2228),10060,22348,10060,219,22212]],(-14),10060,2^60⟩,⟨EasternCensus.owner78,true,#[#[604372,595009,599707,587419,588453,600741,588453,600741],#[158738,171026,158738,174644,172060,159772,164470,157155]],(-14),759479,2^60⟩),(⟨EasternCensus.owner79,false,#[#[18432,0,(-18432),(-73728),(-18432),0,55296,73728],#[(-73728),(-18432),0,55296,73728,55296,0,(-18432)]],(-14),0,2^60⟩,⟨EasternCensus.owner79,true,#[#[18432,0,(-18432),(-73728),(-92160),(-36864),(-18432),24778],#[0,18432,73728,220651,73728,55296,0,(-18432)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[1055898,1064520,1035848,1007176,1010091,1038988,1067660,1096332],#[(-40434),(-11762),25178,45807,48722,20050,(-8622),0]],(-14),1055898,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-9905),(-6054),(-34726),(-60483),(-60483),(-28672),0,(-9469)],#[751792,742323,781282,802806,802806,780618,748377,752228]],(-14),742323,2^60⟩),(⟨EasternCensus.owner82,false,#[#[40339,24385,0,(-36715),(-36715),(-3196),27524,208179],#[662533,682595,718013,746835,746835,716115,685735,669781]],(-14),710119,2^60⟩,⟨EasternCensus.owner82,true,#[#[1192714,1014128,983408,953028,953028,986547,1017267,1193149],#[(-13134),17586,51106,81826,81826,51446,20726,0]],(-14),1034853,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[73951,57567,32768,16384,0,9205,(-7179),(-43657)],#[117607,101223,64746,73951,57567,41183,24799,0]],(-14),73950,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-132956),(-92642),(-76258),(-10425),6604,(-16384),0,16384],#[(-132956),(-116572),(-100188),(-105850),(-22111),(-40314),0,16384]],(-14),(-116572),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,261099,156726,652712,193944,535768,1288192,1204959,165942,3118080,156726,2227200,1204959,1204956,1204960,1204971,1204958,3325952,1204964,592120,(-748036),4887552,1204961,1204959,866526,1419306,1204959,6974464,1204959,1204973,467745,361823,2124800,6773760,32768,1204959,450337,4849664,32768,5152768,32768,1204967,1435256,1204959,32768,7275520,193944,1204959,1204960,1204967,32768,1860115,534769,4963328,1204960,1204959,32768,8881152,32768,1204959,1631269,1204973],#[0,2825975,1925033,1536203,1537599,1936254,2894234,0,0,0,891071,597798,597798,889451,1542885,0,1912153,0,359526,131072,131072,358860,891604,1972064,1538243,597798,131072,0,0,131072,600938,1538677,0,597798,131072,0,0,131072,603852,1545470,1920901,890811,359880,131072,131072,360732,889706,0,0,1543348,890709,600938,600940,890046,1556238,2961805,0,2841920,0,1543448,1544262,1952194,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975831477550206
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3618⟩),(5,⟨1,1,624⟩,⟨1,1,284⟩),(7,⟨1,1,2916⟩,⟨1,1,4372⟩),(8,⟨1,1,10004⟩,⟨1,1,4742⟩),(9,⟨1,1,2826⟩,⟨1,1,9454⟩),(11,⟨1,1,118⟩,⟨1,1,(-222)⟩),(13,⟨1,1,118⟩,⟨1,1,(-222)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m123,m123,m123,m123,m123,m123,m123,m123,m124,m123,m123,m2,m123,m117,m123,m123,m123,m123,m123,m53,m123,m123,m123,m4,m123,m123,m123,m123,m123,m5,m123,m123,m123,m123,m6,m7,m123,m123,m123,m89,m123,m87,m123,m123,m123,m123,m123,m10,m123,m123,m123,m123,m123,m123,m123,m9,m123,m123,m123,m12,m123,m123,m123,m123]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3618 #[0,(-12663),(-25326),(-37989),(-50652),(-63315),(-75978),(-88641),(-101304)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 624 #[0,(-2184),(-4368),(-6552),(-8736),(-10920),(-13104),(-15288)]) (.straight 1 284 #[0,(-994),(-1988),(-2982),(-3976),(-4970),(-5964),(-6958)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[14336,10240,4096,0,(-2048),(-8192),(-10240),(-16384),(-20480),(-26624),(-28672),(-24705),(-32832),(-40960),(-47104)]) (.tiny #[126976,124928,118784,112640,110592,88064,69632,63488,61440,55296,49152,30720,12288,6144,0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2916 #[0,(-10206),(-20412),(-30618),(-40824),(-51030)]) (.straight 1 4372 #[0,(-15302),(-30604),(-45906),(-61208),(-76510)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 10004 #[0,(-35014),(-70028),(-105042),(-140056)]) (.straight 1 4742 #[0,(-16597),(-33194),(-49791),(-66388)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 2826 #[0,(-9891),(-19782),(-29673),(-39564),(-49455)]) (.straight 1 9454 #[0,(-33089),(-66178),(-99267),(-132356),(-165445)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 118 #[0,(-413),(-826),(-1239),(-1652),(-2065)]) (.straight 1 (-222) #[0,777,1554,2331,3108,3885]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 118 #[0,(-413),(-826),(-1239),(-1652)]) (.straight 1 (-222) #[0,777,1554,2331,3108]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-102086),(-51043),(-108036),(-56993),(-75268),(-83460),(-71135),(-62943),(-38367),(-30175),(-21983),(-13791),(-5599),6726,14918]) (.tiny #[255332,230756,217778,209586,185010,148836,135858,127666,103090,90112,53938,45746,21170,19189,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[1102291,1048625,1050212,1046726,1048313,1048313,1048262,1046414,1046363,1047950,1047950,1047899,1046051,1046000,1047587]) (.tiny #[57945,2239,2187,52,0,566,566,(-1621),(-1055),(-1055),(-1106),(-2676),(-2676),(-2109),(-2109)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[27967,(-2318),(-5140),(-5140),(-3463),(-3463),(-6285),(-4608),(-4608),(-4608),(-2869),(-2868),(-5690),(-3951),32401]) (.tiny #[1829428,1810586,1808885,1810284,1811684,1808222,1809621,1811021,1811021,1809320,1810720,1812120,1808657,1810057,1830298]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChart4af737fe42
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart13892ad236
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,11,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-12173),(-8695),(-5217),(-1739),1739,5217,8695,12173]),(-66),15960,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-3409),(-2435),(-1461),(-487),487,1461,2435,3409]),(-46),(-1461),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-1470),(-1050),(-630),(-210),210,630,1050,1470]),(-52),630,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[630913,620529,617438,614264,646110,593495,583110,638800],#[(-580612),(-590997),(-601381),(-604471),(-607646),(-618031),(-628415),(-638800)],#[0,208206,(-9234),(-19474),(-26052),(-36292),(-50628),(-7825)]],(-6),18105,2^60⟩,⟨EasternCensus.owner34,true,#[#[18468,16384,10240,0,(-2084),(-12324),(-22564),(-32804)],#[88136,81992,75848,123198,63524,53284,43044,32804],#[100077,36900,34852,28708,18468,8192,(-2048),0]],(-16),88136,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-6622),(-4730),(-2838),(-946),946,2838,4730,6622]),(-37),2482,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-21294),(-15210),(-9126),(-3042),3042,9126,15210,21294]),(-49),41082,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-28217),(-20155),(-12093),(-4031),4031,12093,20155,28217]),(-28),(-3966),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-45325),(-32375),(-19425),(-6475),6475,19425,32375,45325]),(-33),(-18551),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[(-22673),(-16195),(-9717),(-3239),3239,9717,16195,22673]),(-43),24209,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[508061,512157,546406,515648,519744,515648,508958,505097],#[(-3396),(-7492),(-14183),(-10087),(-10691),(-6595),(-2499),(-6595)]],(-12),505561,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-8957),(-1529),2567,(-1529),0,4096,0,(-12288)],#[0,4096,5625,1529,8957,13053,8957,29827]],(-10),4096,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-273),(-195),(-117),(-39),39,117,195,273]),(-35),2521,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[1666,1190,714,238,(-238),(-714),(-1190),(-1666)]),(-35),2322,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-273),(-195),(-117),(-39),39,117,195,273]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[1666,1190,714,238,(-238),(-714),(-1190),(-1666)]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[88278,80086,65536,40960,0,8192,0,85315],#[1302,0,(-8192),0,(-8192),(-32768),(-73728),(-88278)]],(-14),0,2^60⟩,⟨EasternCensus.owner67,true,#[#[205741,202319,196046,187854,189383,205743,202098,232000],#[(-14244),(-6052),(-1529),85118,8192,0,(-6274),(-9696)]],(-14),196045,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-67643),(-56876),(-46109),(-4836),52218,(-37917),(-27151),(-18959)],#[(-29725),(-18959),(-10767),0,64629,0,10767,18959],#[(-44139),(-33372),(-25180),(-14413),0,(-14413),(-3647),4545]],(-28),(-44139),2^60⟩,⟨EasternCensus.owner68,true,#[#[247876,232012,217064,192488,167912,138500,122635,107688],#[(-247876),(-271535),(-287400),(-303264),(-309766),(-365964),(-380912),(-396776)],#[39524,14948,0,(-15865),10402,(-78564),(-94429),(-110293)]],(-14),(-125761),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-188),(-387),(-2102),398,398,199,0,(-1715)],#[53406,(-2888),(-387),(-387),(-387),(-2301),(-2501),0],#[12833,(-2501),0,0,8269,(-1914),(-2113),18635]],(-21),(-508),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,(-2268),(-1427),(-1427),(-1627),(-2855),(-2855)],#[2069,0,(-199),642,2113,(-1627),(-786),55866],#[15493,199,0,841,841,(-1427),(-586),15106]],(-21),1041,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-49152),(-36864),(-12288),0,0,(-12288),(-36864),(-73728)],#[(-728308),(-703732),(-691444),(-512971),(-679156),(-691444),(-716020),(-752884)]],(-7),(-726772),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-79845),(-42981),(-18405),(-6117),44994,0,0,(-5856)],#[(-67872),(-31008),(-6432),151177,5856,0,0,6117]],(-21),1536,2^60⟩),(⟨EasternCensus.owner72,false,#[#[0,0,(-261),(-261),(-261),648,648,387],#[30870,261,0,0,0,(-261),648,36672],#[609212,612287,610122,610122,610122,609861,612252,613065]],(-21),614207,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4608),(-2659),(-709),(-709),(-3568),(-1618),331,(-187)],#[2337,(-522),1427,3377,3377,0,1949,35679],#[(-2990),(-1040),(-1040),(-3899),(-1949),0,0,(-3377)]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-20318),(-20318),(-24576),0,6378,(-24576),7217,(-147456)],#[(-447533),(-422957),(-412941),(-427215),(-369740),(-451791),(-500943),(-547568)]],(-7),(-444461),2^60⟩,⟨EasternCensus.owner74,true,#[#[32576,0,0,24576,24576,24576,0,(-10404)],#[(-24576),(-24576),0,0,0,(-24576),(-57152),(-65038)]],(-9),3072,2^60⟩),(⟨EasternCensus.owner75,false,#[#[7219,(-3021),0,(-10240),0,10240,4323,14563],#[103277,113517,107601,117841,128081,117841,120861,110621]],(-14),117840,2^60⟩,⟨EasternCensus.owner75,true,#[#[7378,(-2862),0,(-10240),(-11848),(-1608),(-1967),8273],#[(-9882),358,0,10240,8632,(-1608),1253,(-8987)]],(-14),(-1609),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,(-22528),(-51138),(-47073),(-47073),(-51138),(-28610),(-51138)],#[104762,28610,51138,47073,47073,52565,28610,0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,22528,0,4065,4065,0,22528,302023],#[712702,735230,757758,756552,753693,757758,735230,815672]],(-14),757758,2^60⟩),(⟨EasternCensus.owner77,false,#[#[11782,(-19384),0,(-20480),(-12580),(-4835),(-19148),1332],#[(-21812),(-1332),(-15645),(-7900),0,(-20480),(-1096),(-21576)]],(-14),(-20480),2^60⟩,⟨EasternCensus.owner77,true,#[#[3483,(-16997),3483,(-16997),3483,0,(-11925),30440],#[(-25552),(-5072),(-16997),(-20480),0,(-20480),0,(-20480)]],(-14),(-16997),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[9625,20871,10943,0,10240,22528,10240,16969],#[(-6729),0,(-12288),0,10240,(-703),(-10631),10917]],(-14),10240,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-895),(-8860),1608,(-10680),(-12288),0,(-12288),0],#[0,12288,0,14336,10680,(-1608),8860,2943]],(-14),0,2^60⟩),(⟨EasternCensus.owner79,false,#[#[39235,20803,(-34493),0,(-4681),(-15161),(-33593),(-15161)],#[(-19332),(-900),(-19332),(-29813),138269,0,(-18432),(-73728)]],(-14),(-34494),2^60⟩,⟨EasternCensus.owner79,true,#[#[302995,321427,302995,279075,228048,283344,301776,283344],#[(-36864),(-55296),0,18432,0,(-51028),(-74948),(-56516)]],(-14),246479,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[18362,28672,0,(-27471),(-25580),(-1914),25035,26248],#[0,1213,28162,51828,53719,26248,(-2424),7886]],(-14),26248,2^60⟩,⟨EasternCensus.owner81,true,#[#[205601,0,(-23607),(-47756),(-50615),(-20285),8387,205213],#[620040,648712,679041,707713,704855,680706,657099,657317]],(-14),657098,2^60⟩),(⟨EasternCensus.owner82,false,#[#[63354,32634,1914,(-28806),(-28806),1329,32049,54786],#[(-54786),(-32049),0,28806,28806,(-1914),(-32634),(-63354)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[938910,917604,888897,859608,856750,890328,924100,1096351],#[(-67351),(-33579),0,30720,27861,(-1427),(-30135),(-51440)]],(-14),887469,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[75704,59320,35813,19429,(-15852),0,(-16384),(-40807)],#[93005,126403,52197,68049,51665,16384,0,(-23507)]],(-14),52197,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-17301),0,16384,85009,81920,65536,81920,98304],#[(-16384),0,16384,0,49152,65536,82837,99221]],(-14),81920,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256779,157319,1115730,194767,546226,985088,1115731,166535,3118080,157319,2227200,1115731,1115732,154420,691570,184076,3325952,979733,584164,98336,4887552,418136,611730,1115731,1468444,174728,6974464,1115730,1115735,467721,359665,2124800,6773760,32768,416664,450313,4849664,32768,5152768,32768,1115732,1415056,1115731,32768,7275520,194767,1115735,447292,1035423,32768,1115736,533868,4963328,1115732,1115731,32768,8881152,32768,435151,1115735,1406022],#[0,2837476,1932030,1537583,1539531,1937239,2867718,0,0,0,890624,0,602049,889197,1545868,0,1914343,893324,359374,131072,131072,357947,892538,1961821,1539403,598412,131072,0,0,131072,604908,1539015,0,598412,131072,0,0,131072,606799,1547284,1920019,891410,359608,131072,131072,360941,890624,0,0,1543483,891012,601271,598413,889584,1556224,2915609,0,2841335,0,1545470,1543386,1941094,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975831477679230
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3478⟩),(5,⟨1,1,974⟩,⟨1,1,420⟩),(7,⟨1,1,1892⟩,⟨1,1,6084⟩),(8,⟨1,1,12288⟩,⟨1,1,8062⟩),(9,⟨1,1,12950⟩,⟨1,1,6478⟩),(11,⟨1,1,78⟩,⟨1,1,(-476)⟩),(13,⟨1,1,78⟩,⟨1,1,(-476)⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m125,m125,m125,m125,m125,m125,m125,m125,m126,m125,m125,m2,m125,m117,m125,m125,m125,m125,m125,m53,m125,m125,m125,m4,m125,m125,m125,m125,m125,m5,m125,m125,m125,m125,m6,m7,m125,m125,m125,m89,m125,m87,m125,m125,m125,m125,m125,m10,m125,m125,m125,m125,m125,m125,m125,m9,m125,m125,m125,m12,m125,m125,m125,m125]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3478 #[0,(-12173),(-24346),(-36519),(-48692),(-60865),(-73038),(-85211),(-97384)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 974 #[0,(-3409),(-6818),(-10227),(-13636),(-17045),(-20454),(-23863)]) (.straight 1 420 #[0,(-1470),(-2940),(-4410),(-5880),(-7350),(-8820),(-10290)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[50301,39916,29532,19148,16057,12882,2498,(-7887),(-18271),(-21362),(-24536),(-34921),(-45305),(-55690),0]) (.tiny #[106604,100460,94316,88136,81992,71752,61512,51272,49188,43044,32804,30720,20480,10240,0]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1892 #[0,(-6622),(-13244),(-19866),(-26488),(-33110)]) (.straight 1 6084 #[0,(-21294),(-42588),(-63882),(-85176),(-106470)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 8062 #[0,(-28217),(-56434),(-84651),(-112868)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12950 #[0,(-45325),(-90650),(-135975),(-181300),(-226625)]) (.straight 1 6478 #[0,(-22673),(-45346),(-68019),(-90692),(-113365)]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 78 #[0,(-273),(-546),(-819),(-1092),(-1365)]) (.straight 1 (-476) #[0,1666,3332,4998,6664,8330]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 78 #[0,(-273),(-546),(-819),(-1092)]) (.straight 1 (-476) #[0,1666,3332,4998,6664]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-97368),(-86602),(-78410),(-67643),(-56876),(-67643),(-56876),(-48684),(-37918),(-29726),(-37917),(-27151),(-18959),(-8192),0]) (.tiny #[0,(-23659),(-39524),(-55388),(-79964),(-118088),(-133952),(-148900),(-173476),(-198052),(-227464),(-243329),(-258277),(-274141),(-289088)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[53218,(-3076),(-3275),(-4990),(-2490),(-2490),(-2689),(-4403),(-4603),(-2103),(-2103),(-2302),(-4016),(-4216),(-1715)]) (.tiny #[2069,0,(-199),(-2268),(-2467),(-1627),(-1627),(-3895),(-3054),(-3054),(-3254),(-4482),(-4482),(-3641),53011]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[30870,261,0,0,(-261),(-261),(-261),(-522),(-522),(-522),387,387,126,1035,37059]) (.tiny #[(-2271),(-5130),(-3181),(-1232),(-1231),(-4608),(-2659),(-710),(-709),(-3568),(-1619),331,(-187),1762,35492]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137598+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart13892ad236
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart87edfd036c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{8,11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,12,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-58),(-2048),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-11844),(-8460),(-5076),(-1692),1692,5076,8460,11844]),(-66),15584,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-46),(-534),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-52),534,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-55033),(-65273),(-70350),(-76494),(-86734),(-93281),(-103521),(-109665)],#[55033,48487,38247,33170,27026,16786,10240,0],#[62823,57746,51602,41362,34816,24576,14336,0]],(-6),32767,2^60⟩,⟨EasternCensus.owner34,true,#[#[6626,0,(-6144),(-16384),(-24022),(-37053),(-53991),11605],#[0,(-13031),(-19657),16107,(-36041),(-43679),(-60617),(-73648)],#[77361,0,(-5321),(-11465),(-21705),(-36041),(-50377),(-48329)]],(-16),(-71600),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-5285),(-3775),(-2265),(-755),755,2265,3775,5285]),(-37),2291,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33334),(-23810),(-14286),(-4762),4762,14286,23810,33334]),(-40),51716,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-22211),(-15865),(-9519),(-3173),3173,9519,15865,22211]),(-28),(-2250),2^60⟩),(⟨EasternCensus.owner48,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-33),(-16896),2^60⟩,⟨EasternCensus.owner48,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-41),1536,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[(-9348),(-5252),(-9348),0,4096,0,(-4719),(-8815)],#[(-4630),(-8726),(-13444),(-4096),0,(-4096),0,(-4096)]],(-12),(-9349),2^60⟩,⟨EasternCensus.owner61,true,#[#[(-44130),(-40034),0,(-33359),(-32470),0,(-32470),(-41640)],#[(-4096),0,889,3468,7564,11660,7564,(-4724)]],(-10),(-32470),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-35),2382,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-35),2382,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-1246),(-890),(-534),(-178),178,534,890,1246]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[24750,16558,24750,16560,23680,8192,0,28667],#[(-13883),(-36014),(-44206),0,(-52575),(-60764),21156,(-60764)]],(-14),(-36015),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-6674),0,8192,0,(-15320),17327,17448,9256],#[(-69753),(-77945),(-53369),0,(-53369),(-68689),(-60497),(-14462)]],(-14),(-60497),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-90984),68050,(-66117),(-9562),58467,(-33059),(-16384),(-8192)],#[(-74600),(-57925),(-49733),(-33059),(-24867),(-16675),0,8192],#[0,16675,24867,82433,49733,57925,74600,82792]],(-28),(-1),2^60⟩,⟨EasternCensus.owner68,true,#[#[64500,42280,120094,11868,0,(-22220),(-44439),(-66659)],#[(-64500),(-72692),(-94911),(-38071),(-129000),(-151219),(-173439),(-181631)],#[(-350326),(-358518),(-380738),(-357800),(-425177),(-437046),(-459265),(-467457)]],(-14),(-481486),2^60⟩),(⟨EasternCensus.owner70,false,#[#[0,0,0,1067,1067,1067,1067,1067],#[(-1067),(-1067),0,0,0,0,0,1067],#[503190,485613,486680,486680,494155,486680,486680,507458]],(-21),490776,2^60⟩,⟨EasternCensus.owner70,true,#[#[775491,775491,776558,777270,777270,777270,779048,779048],#[631546,573720,573720,575498,575498,575498,576210,636525],#[16866,0,0,1778,1778,1778,2490,21845]],(-21),1356863,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-12288),0,24576,36864,55066,24576,0,(-36864)],#[(-12288),12288,24576,36864,36864,24576,0,43832]],(-7),26112,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-110592),(-61440),(-24576),0,12288,12288,12288,12288],#[(-122880),(-86016),(-61440),(-49152),(-49152),(-49152),(-49152),0]],(-21),(-35328),2^60⟩),(⟨EasternCensus.owner72,false,#[#[218014,0,267,267,267,800,800,800],#[555457,520963,521229,521496,533784,521496,522030,558480],#[428168,432678,428702,428702,436177,434456,429859,431192]],(-21),955072,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-8343),(-7098),(-5853),(-5853),(-5142),(-3897),(-2652),(-3363)],#[33250,0,(-534),711,1956,1245,2490,3735],#[(-1956),0,0,0,1245,2490,2490,3023]],(-21),(-1),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[0,0,6333,30909,36873,11149,17202,(-7552)],#[(-89548),(-64972),(-51167),(-58639),59241,(-83215),0,(-206095)]],(-7),(-55567),2^60⟩,⟨EasternCensus.owner74,true,#[#[0,0,0,0,(-11043),(-25736),(-50312),(-81036)],#[(-568884),(-583577),(-594620),(-594620),(-594620),(-537996),(-619196),(-668348)]],(-9),(-591548),2^60⟩),(⟨EasternCensus.owner75,false,#[#[363031,365257,355017,344777,356708,366948,356708,366948],#[(-75019),(-64779),(-75019),(-63088),(-52848),(-63088),(-73328),(-60150)]],(-14),291929,2^60⟩,⟨EasternCensus.owner75,true,#[#[6592,(-3648),0,(-10240),(-12734),18042,(-5970),4270],#[(-4270),5970,2494,12734,10240,0,3648,(-6592)]],(-14),0,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[791429,823669,791429,788577,788577,791429,817967,791429],#[0,(-82046),(-59518),(-56665),(-56665),(-59518),(-82046),6047]],(-14),731911,2^60⟩,⟨EasternCensus.owner76,true,#[#[303769,8993,(-11756),(-2853),(-4631),0,22528,308749],#[57021,(-25381),7125,1778,0,8903,(-11846),(-34374)]],(-14),(-2853),2^60⟩),(⟨EasternCensus.owner77,false,#[#[68507,18378,1067,(-19413),(-12293),0,20480,69041],#[(-40960),(-20480),0,12293,19413,(-1067),(-18378),(-38858)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[497948,477468,483964,463484,464373,480849,505155,552471],#[(-218998),(-194692),(-174212),(-157736),(-156847),(-177327),(-170831),(-191311)]],(-14),306637,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[327191,303950,316238,303950,318376,330664,318820,331108],#[(-12288),0,(-11844),2582,14870,2582,14870,2582]],(-14),318820,2^60⟩,⟨EasternCensus.owner78,true,#[#[21818,7482,46360,0,(-2494),9794,4714,17002],#[(-97141),(-84853),(-89933),(-75597),(-78091),(-92427),(-87621),(-99909)]],(-14),(-80139),2^60⟩),(⟨EasternCensus.owner79,false,#[#[18432,0,5166,(-13266),(-31698),(-37434),(-55866),(-37434)],#[0,18432,0,(-5736),(-24168),(-42600),(-37434),(-55866)]],(-14),(-37434),2^60⟩,⟨EasternCensus.owner79,true,#[#[129374,147806,129374,110942,92510,143935,162367,143935],#[(-14562),(-32994),18432,36864,18432,0,(-18432),0]],(-14),129373,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[17864,28672,0,(-24932),(-24932),0,22970,20888],#[(-3023),(-5105),17864,42796,42796,17864,(-10808),0]],(-14),17864,2^60⟩,⟨EasternCensus.owner81,true,#[#[41729,44345,23153,(-1778),0,26710,55382,46709],#[(-4980),(-13653),15019,41729,43507,18576,(-2616),0]],(-14),41729,2^60⟩),(⟨EasternCensus.owner82,false,#[#[725060,713695,682975,652255,652255,682975,707993,729954],#[(-46978),(-25018),0,31345,30720,0,(-30720),(-42085)]],(-14),682975,2^60⟩,⟨EasternCensus.owner82,true,#[#[235290,54585,31345,625,2404,33124,63844,240270],#[(-79746),(-63844),(-33124),0,(-625),(-31345),(-54585),(-74767)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[32768,16384,0,16384,0,(-46136),(-13872),(-78904)],#[0,56601,(-32768),(-49152),(-95288),(-78904),(-95288),(-111672)]],(-14),(-78904),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-316384),(-297140),(-280756),(-297140),(-218080),(-263238),(-243994),(-227610)],#[(-72390),(-53146),(-36762),(-19244),(-2860),(-19244),0,16384]],(-14),(-300000),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249716,156360,411771,203637,532577,985088,564086,165576,3118080,156360,2227200,861944,933987,933986,1264060,180378,3325952,955188,933985,933985,4887552,933985,933985,933985,1398822,219934,6974464,933985,933987,464357,933985,2124800,6773760,32768,933985,446949,4849664,32768,5152768,32768,933987,1353121,251595,32768,7275520,203637,933986,933985,933988,32768,1852979,529994,4963328,933985,442656,32768,8881152,32768,407638,933988,933987],#[0,2847314,1933705,1542184,1543428,1942431,2848367,0,0,0,892044,605680,0,893823,1552862,0,1916080,893111,358668,131072,131072,359736,895601,1955835,1540761,598199,131072,0,0,131072,611736,1545742,0,598199,131072,0,0,131072,613246,1553217,1925429,893111,359736,131072,131072,360804,895602,0,0,1543875,893823,599978,601756,894891,1558438,3005661,0,2870766,0,1548591,1546454,1947558,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4250975831477677182
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3384⟩),(5,⟨1,1,356⟩,⟨1,1,356⟩),(7,⟨1,1,1510⟩,⟨1,1,12288⟩),(8,⟨1,1,9524⟩,⟨1,1,6346⟩),(9,⟨1,1,12288⟩,⟨1,1,0⟩),(11,⟨1,1,356⟩,⟨1,1,356⟩),(13,⟨1,1,356⟩,⟨1,1,356⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m127,m127,m127,m127,m127,m127,m127,m127,m128,m127,m127,m2,m127,m117,m127,m127,m127,m127,m127,m53,m127,m127,m127,m4,m127,m127,m127,m127,m127,m5,m127,m127,m127,m127,m6,m7,m127,m127,m127,m89,m127,m87,m127,m127,m127,m127,m127,m10,m127,m127,m127,m127,m127,m127,m127,m9,m127,m127,m127,m12,m127,m127,m127,m127]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344]) (.straight 1 3384 #[0,(-11844),(-23688),(-35532),(-47376),(-59220),(-71064),(-82908),(-94752)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984),(-6230),(-7476),(-8722)]) (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984),(-6230),(-7476),(-8722)]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-10240),(-16786),(-27026),(-32103),(-38248),(-48488),(-55034),(-65274),(-71418),(-76495),(-86735),(-93281),(-103521),(-109665)]) (.tiny #[6626,(-6405),(-13031),(-19657),(-29415),(-37053),(-53991),(-67022),(-73648),(-79792),(-90032),(-97670),(-114608),(-127639),(-62043)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1510 #[0,(-5285),(-10570),(-15855),(-21140),(-26425)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9524 #[0,(-33334),(-66668),(-100002),(-133336)]) (.straight 1 6346 #[0,(-22211),(-44422),(-66633),(-88844)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers48,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984),(-6230)]) (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984),(-6230)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984)]) (.straight 1 356 #[0,(-1246),(-2492),(-3738),(-4984)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-165584),(-148909),(-140717),(-124043),(-115851),(-107659),(-90984),(-82792),(-66118),(-57926),(-49734),(-33059),(-24867),(-8192),0]) (.tiny #[0,(-22220),(-30412),(-52632),(-64500),(-86720),(-108939),(-131159),(-139351),(-161571),(-173439),(-195659),(-217878),(-240098),(-248290)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-1067),(-1067),(-1067),(-1067),0,0,0,0,0,1067,1067,1067,1067,1067,2134]) (.tiny #[1407037,1349211,1349211,1349211,1350278,1350989,1350989,1350990,1352768,1352768,1352768,1353480,1354546,1355258,1415573]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[773471,555457,520963,521229,521230,521230,521496,521763,521763,521763,522296,522296,522296,522830,559280]) (.tiny #[24907,(-8343),(-8877),(-7632),(-6387),(-7098),(-5853),(-4608),(-4608),(-3897),(-2652),(-1407),(-2118),(-873),372]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChart87edfd036c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta2c702391e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,19,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner17,false,(Array.replicate 8 #[8148,5820,3492,1164,(-1164),(-3492),(-5820),(-8148)]),(-58),(-2608),2^60⟩,⟨EasternCensus.owner17,true,(Array.replicate 8 #[(-11466),(-8190),(-4914),(-1638),1638,4914,8190,11466]),(-66),15152,2^60⟩),(⟨EasternCensus.owner32,false,(Array.replicate 7 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-46),(-3072),2^60⟩,⟨EasternCensus.owner32,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-52),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-10240),(-12827),(-14875),(-21019),18044,(-25115),(-27163),(-29211)],#[10240,8192,2048,0,(-2048),(-4096),(-6144),(-8192)],#[(-1183749),(-1185797),(-1188384),(-1190432),(-1196576),(-1202720),(-1212960),(-1195013)]],(-6),(-1194528),2^60⟩,⟨EasternCensus.owner34,true,#[#[136472,129789,123645,113405,103165,92925,82685,76002],#[53787,43547,37403,30720,20480,10240,0,(-10240)],#[32768,22528,16384,10240,0,(-10779),(-21019),(-31259)]],(-16),144125,2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-8225),(-5875),(-3525),(-1175),1175,3525,5875,8225]),(-37),2711,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-8491),(-6065),(-3639),(-1213),1213,3639,6065,8491]),(-49),17305,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[10752,7680,4608,1536,(-1536),(-4608),(-7680),(-10752)]),(-35),10752,2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩)),((⟨EasternCensus.owner61,false,#[#[0,4096,3977,16265,20361,16265,18432,14336],#[(-14336),(-12169),(-16265),(-3977),23498,0,4096,0]],(-12),4096,2^60⟩,⟨EasternCensus.owner61,true,#[#[(-4096),0,1929,6025,6025,34158,6025,(-4096)],#[0,4096,4096,8192,10121,14217,10121,(-2167)]],(-10),10121,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-35),1536,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[4818,(-7340),(-10121),(-16384),(-8192),0,14239,22431],#[(-29771),37123,(-7340),852,9044,2781,0,(-8192)]],(-14),(-7340),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-277461),(-252885),(-244693),(-252885),(-256162),(-243540),(-235348),(-227156)],#[(-867204),(-859012),(-846390),(-838198),(-766647),(-849667),(-825091),(-807338)]],(-14),(-1094360),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-106421),0,(-75798),(-64178),(-45175),(-36983),(-17979),(-9787)],#[(-92419),(-73415),(-61796),(-46220),(-31173),(-22981),1595,9787],#[(-117523),(-92947),(-84755),(-46543),(-54132),(-38556),0,(-15317)]],(-28),(-117523),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-283583),(-291775),(-299967),(-321471),(-346047),(-357311),(-318141),(-296734)],#[283583,262079,253887,245695,221119,196543,188351,180159],#[0,(-21504),(-29696),(-37888),(-62464),(-87040),(-95232),(-103424)]],(-14),(-116736),2^60⟩),(⟨EasternCensus.owner70,false,#[#[439598,439598,441646,445742,447790,447790,449838,451886],#[49691,0,4096,6144,8343,8192,10240,78363],#[151089,145634,149730,151778,174457,153826,155874,183037]],(-21),605712,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[55835,0,0,0,0,0,0,55835],#[14875,0,0,3277,0,0,0,819]],(-21),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-61440),(-24576),0,17236,12288,0,61602,7168],#[(-36864),0,24576,36864,36864,24576,0,(-36864)]],(-7),(-23040),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-43137),0,36864,100891,111131,73728,82631,94919],#[(-227274),(-190410),(-70581),(-153546),0,(-132355),(-132355),(-89217)]],(-21),(-57091),2^60⟩),(⟨EasternCensus.owner72,false,#[#[578048,576992,580100,583208,587451,589423,589423,590340],#[(-3108),0,3108,7351,20706,8267,10240,53787],#[(-12432),(-5080),(-5080),(-1973),0,0,2052,16240]],(-21),589866,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-173378),(-173378),(-173378),(-173453),(-173453),(-173378),(-173378),(-173378)],#[180375,180375,180450,180450,180450,180450,180375,180450],#[(-9777),0,(-11530),(-11605),(-11605),(-11530),(-11530),(-9777)]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-24576),0,24576,49152,55425,24576,(-24576),(-12353)],#[(-1019176),(-994600),(-970024),(-916227),(-945448),(-960808),(-912120),(-992849)]],(-7),(-966952),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-34439),(-49378),(-226),24350,24350,9620,0,(-51416)],#[(-44059),(-58788),(-9636),97027,94601,0,(-24576),(-1170)]],(-9),(-31367),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-20879),(-10639),(-11469),(-21709),(-13538),(-3298),(-1153),0],#[0,1153,3298,13538,22442,11469,10639,30634]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[35786,25546,35786,25546,22269,32509,23951,34191],#[(-420099),(-409859),(-418417),(-408177),(-411454),(-421694),(-411454),(-421694)]],(-14),(-385908),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[70171,92699,74267,74116,76315,74267,96795,74267],#[(-74267),(-96795),(-70171),(-76315),(-74116),(-67972),(-92699),0]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[283087,0,(-20631),(-18583),(-18583),(-20631),1897,283087],#[78514,(-1897),20631,18583,18583,20631,0,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[49950,29470,20480,0,6575,5120,29470,67562],#[(-20480),25029,24350,50370,29470,8990,0,(-20480)]],(-14),29470,2^60⟩,⟨EasternCensus.owner77,true,#[#[59370,15823,4786,3277,0,4786,29135,59370],#[(-13312),11038,31518,36303,62777,31518,20480,0]],(-14),36303,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-8655),0,(-550),(-11523),(-4948),7340,(-3331),8957],#[(-448189),(-435901),(-446572),(-434284),(-425380),(-438682),(-439231),(-430576)]],(-14),(-439232),2^60⟩,⟨EasternCensus.owner78,true,#[#[0,356,3277,(-9011),(-12288),0,(-12288),0],#[356,12644,356,14411,11135,(-2921),0,528]],(-14),356,2^60⟩),(⟨EasternCensus.owner79,false,#[#[18432,0,(-55296),0,18432,36864,47179,68608],#[0,18432,28747,47179,102475,120907,102475,47179]],(-14),65611,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-258819),(-240387),(-258819),(-314115),(-258819),(-240387),(-229888),(-234232)],#[4344,0,10499,227533,84227,65795,10499,28931]],(-14),(-229888),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[421910,440881,412209,393626,395975,416305,444977,660555],#[(-56956),(-51351),(-22679),(-2350),0,(-18583),(-47255),(-28284)]],(-14),393625,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,4786,(-19790),(-42318),(-42318),(-19790),6834,0],#[6834,0,26624,49152,49152,26624,2048,6834]],(-14),6834,2^60⟩),(⟨EasternCensus.owner82,false,#[#[132150,(-34277),(-64997),(-93820),(-91470),(-60750),(-30181),0],#[98045,128226,158795,189515,191865,163042,132322,126717]],(-14),98045,2^60⟩,⟨EasternCensus.owner82,true,#[#[485398,465607,436935,406215,406215,436935,467655,485398],#[(-48462),(-30720),0,30720,30720,0,(-28672),(-48462)]],(-14),436935,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[49912,56686,0,(-1132),(-17516),(-33900),(-50284),(-93340)],#[93340,94542,33900,17516,1132,0,(-16384),(-49912)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-90602),(-58163),(-41779),25525,(-16384),0,32439,48823],#[(-123042),(-90602),(-74218),(-57834),(-48823),(-32439),0,16384]],(-14),(-74219),2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.frozen ⟨#[19,39,59],(-5),(-3)⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,261485,158720,599341,190460,531650,388684,623033,167936,3118080,158720,2227200,599341,599345,599342,1355347,599341,3325952,975340,599342,201092,4887552,465435,599341,599341,1368272,599342,6974464,599341,1531151,465995,366667,2124800,6773760,32768,599341,448587,4849664,32768,5152768,32768,599345,599350,255687,32768,7275520,190460,1167098,599341,599349,32768,599350,533040,4963328,497739,411572,32768,8881152,32768,599341,599354,1233453],#[0,2834683,1918484,1526225,1526224,1925037,2874158,0,0,0,886709,597941,597941,886709,1533651,0,1912989,890805,354304,131072,131072,354304,904116,1972852,1538512,597941,131072,0,0,131072,599838,1538512,0,600140,131072,0,0,131072,602188,1547135,1920043,894901,360448,131072,131072,360448,894901,0,0,1554971,896949,602037,602037,896949,1565470,3002716,0,2849098,0,1558173,1554896,1953709,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709405183,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4250975831477681278
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2328)⟩,⟨1,1,3276⟩),(5,⟨1,1,2048⟩,⟨1,1,0⟩),(7,⟨1,1,2350⟩,⟨1,1,2426⟩),(8,⟨1,1,12288⟩,⟨1,1,4096⟩),(9,⟨1,1,(-3072)⟩,⟨1,1,0⟩),(11,⟨1,1,2048⟩,⟨1,1,0⟩),(13,⟨1,1,2048⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=8 → s≠10 ∧ s≠11 ∧ s≠12 ∧ s≠13 ∧ s≠17) → chart.extra i s=true:=by
 have blocked8:∀s:Cell,s≠10 ∧ s≠11 ∧ s≠12 ∧ s≠13 ∧ s≠17 → chart.extra 8 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠8 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h8
 by_cases eq8:i=8
 · subst i; exact blocked8 s (h8 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq8) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m129,m129,m129,m129,m129,m129,m129,m129,m130,m129,m129,m2,m129,m117,m129,m129,m129,m129,m129,m53,m129,m129,m129,m4,m129,m129,m129,m129,m129,m5,m129,m129,m129,m129,m6,m7,m129,m129,m129,m89,m129,m87,m129,m129,m129,m129,m129,m10,m129,m129,m129,m129,m129,m129,m129,m9,m129,m129,m129,m12,m129,m129,m129,m129]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2328) #[0,8148,16296,24444,32592,40740,48888,57036,65184]) (.straight 1 3276 #[0,(-11466),(-22932),(-34398),(-45864),(-57330),(-68796),(-80262),(-91728)]) rfl rfl rfl EasternCensus.covers17,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers32,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-2587),(-8192),(-10779),(-12827),(-18971),(-21019),(-23067),(-25115),(-27163),(-29211),(-31259),(-33307),(-35355),(-37403)]) (.tiny #[190259,180019,173336,167192,156952,146712,136472,126232,119549,113405,103165,92925,82685,72445,65762]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 2350 #[0,(-8225),(-16450),(-24675),(-32900),(-41125)]) (.straight 1 2426 #[0,(-8491),(-16982),(-25473),(-33964),(-42455)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 (-3072) #[0,10752,21504,32256,43008,53760,64512]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers61,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-198840),(-179836),(-168217),(-156597),(-137594),(-129402),(-110398),(-102206),(-87159),(-71583),(-59964),(-40960),(-32768),(-8192),0]) (.tiny #[0,(-21504),(-29696),(-37888),(-62464),(-87040),(-95232),(-103424),(-124928),(-149504),(-160768),(-168960),(-177152),(-137982),(-116575)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[489289,439598,439598,441646,445742,447790,447790,449838,451886,455982,455982,458030,460078,462126,530249]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[574940,573884,576992,580100,583208,586315,585259,587232,590340,593448,597690,597690,598607,600580,644127]) (.tiny #[6997,6997,6997,6922,6922,6922,6997,6997,6997,6922,6922,6997,6997,6997,7072]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualCharta2c702391e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf56986487d
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartf56986487d.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartf56986487d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartf56986487d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=31) (h8:q 7=60) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({7,11,13,19,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h8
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
end OriginalBoard8.Tariffs.ActualChartf56986487d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart45245367e1
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart45245367e1.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart45245367e1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart45245367e1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=31) (omit8:q 7≠60) : original q≤550460:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit8)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart45245367e1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd120482193
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137613+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartd120482193.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137613+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartd120482193
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd120482193
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (h9:q 8=13) : original q≤550452:=by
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
 exact actualBothBound chart freeChairs actualChairs 137613 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartd120482193
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd467af0561
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartd467af0561.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137604+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartd467af0561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd467af0561
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (h9:q 8=10) : original q≤550416:=by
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
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartd467af0561
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4af737fe42
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137603+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart4af737fe42.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137603+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4af737fe42
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4af737fe42
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (h9:q 8=17) : original q≤550412:=by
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
end OriginalBoard8.Tariffs.ActualChart4af737fe42
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart13892ad236
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137598+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart13892ad236.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137598+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart13892ad236
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart13892ad236
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (h9:q 8=11) : original q≤550392:=by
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
 exact actualBothBound chart freeChairs actualChairs 137598 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart13892ad236
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart87edfd036c
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137600+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart87edfd036c.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137600+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart87edfd036c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart87edfd036c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (h9:q 8=12) : original q≤550400:=by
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
end OriginalBoard8.Tariffs.ActualChart87edfd036c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta2c702391e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharta2c702391e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharta2c702391e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta2c702391e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h20:q 19=58) (h35:q 34=32) (omit9:q 8≠10 ∧ q 8≠11 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17) : original q≤550468:=by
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
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharta2c702391e
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch2aaaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=31) (p8:q 7=60):original q≤550468:=by
 exact le_trans (ActualChartf56986487d.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaaab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=31) (o8:q 7≠60):original q≤550468:=by
 exact le_trans (ActualChart45245367e1.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=31):original q≤550468:=by
 by_cases e:q 7=60
 · exact pricedBranch2aaaaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaaab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aaabaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (p9:q 8=13):original q≤550468:=by
 exact le_trans (ActualChartd120482193.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaababa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (p9:q 8=10):original q≤550468:=by
 exact le_trans (ActualChartd467af0561.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaababba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (p9:q 8=17):original q≤550468:=by
 exact le_trans (ActualChart4af737fe42.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaababbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (p9:q 8=11):original q≤550468:=by
 exact le_trans (ActualChart13892ad236.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaababbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (p9:q 8=12):original q≤550468:=by
 exact le_trans (ActualChart87edfd036c.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aaababbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (o9:q 8≠10 ∧ q 8≠11 ∧ q 8≠12 ∧ q 8≠13 ∧ q 8≠17):original q≤550468:=by
 exact le_trans (ActualCharta2c702391e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aaababbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (o9:q 8≠10 ∧ q 8≠11 ∧ q 8≠13 ∧ q 8≠17):original q≤550468:=by
 by_cases e:q 8=12
 · exact pricedBranch2aaababbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaababbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaababbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (o9:q 8≠10 ∧ q 8≠13 ∧ q 8≠17):original q≤550468:=by
 by_cases e:q 8=11
 · exact pricedBranch2aaababbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaababbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaababb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (o9:q 8≠10 ∧ q 8≠13):original q≤550468:=by
 by_cases e:q 8=17
 · exact pricedBranch2aaababba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaababbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaabab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32) (o9:q 8≠13):original q≤550468:=by
 by_cases e:q 8=10
 · exact pricedBranch2aaababa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaababb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aaaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p20:q 19=58) (p35:q 34=32):original q≤550468:=by
 by_cases e:q 8=13
 · exact pricedBranch2aaabaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aaabab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem printedThirtyFiveOnThePairInTheEasternSeatSixtyTwoRoom(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62)(p14:q 13=9)(p40:q 39=15)(p56:q 55=8)(p20:q 19=58)(pair:q 34=31 ∨ q 34=32):original q≤550468:=by
 rcases pair with h | h
 · exact pricedBranch2aaaa q p60 p30 p48 p36 p24 p12 p42 p14 p40 p56 p20 h
 · exact pricedBranch2aaaba q p60 p30 p48 p36 p24 p12 p42 p14 p40 p56 p20 h
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.printedThirtyFiveOnThePairInTheEasternSeatSixtyTwoRoom
