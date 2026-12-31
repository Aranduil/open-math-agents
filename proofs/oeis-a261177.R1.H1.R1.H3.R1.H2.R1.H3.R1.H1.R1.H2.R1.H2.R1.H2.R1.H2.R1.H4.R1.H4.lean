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
namespace OriginalBoard8.Tariffs.ActualChart9d374111e9
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-17409),(-12435),(-7461),(-2487),2487,7461,12435,17409]),(-70),14483,2^60⟩),(⟨EasternCensus.owner34,false,#[#[21650,12873,10825,17262,0,6437,12873,(-4389)],#[30427,21650,4389,10825,17262,0,6437,4389],#[(-70583),(-72631),(-74679),0,(-91063),(-105399),(-123831),(-120686)]],(-6),(-53322),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-2926),(-9070),(-15214),0,(-27502),(-33646),(-39790),(-45934)],#[42715,12288,6144,0,(-6144),(-12288),(-18432),(-24576)],#[6144,0,2048,148114,164498,(-16384),(-30720),(-32768)]],(-16),(-31598),2^60⟩)),((⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-39),19968,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-18431),(-13165),(-7899),(-2633),2633,7899,13165,18431]),(-28),(-1170),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner56,false,#[#[(-541257),191488,(-459337),0,(-200850),(-397897),(-393801),(-397897)],#[(-143360),(-98304),(-61440),(-32768),(-12288),0,4096,0]],(-26),(-393801),2^60⟩,⟨EasternCensus.owner56,true,#[#[143360,114688,265509,32768,36864,32768,20480,0],#[12288,16384,12288,0,(-20480),(-49152),(-86016),(-131072)]],(-8),49152,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-2341),(-106496),(-98304),(-45056),(-45056),(-57344),(-40960),(-32768)],#[(-57344),(-40960),(-32768),(-16384),0,8192,24576,32768],#[(-16384),0,8192,32768,40960,49152,65536,73728]],(-28),(-16384),2^60⟩,⟨EasternCensus.owner68,true,#[#[126830,102254,77678,49152,24576,0,(-28526),61440],#[130779,106203,77678,53102,28526,0,(-24576),(-49152)],#[53102,28526,0,14775,(-49152),(-77678),(-102254),(-110446)]],(-14),110445,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[0,0,(-4096),0,0,0,(-4096),(-4096)],#[0,(-4096),0,0,0,(-4096),(-4096),51200],#[14336,0,4096,4096,4096,0,0,14336]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-1246354),(-1246354),(-1246354),(-1246354),(-1246354),(-1246354),(-1246354),(-1246354)],#[1242258,1242258,1242258,1242258,1248402,1242258,1242258,1293458],#[14190,0,0,0,0,0,0,10240]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-61440),(-36864),(-12288),0,0,(-12288),(-36864),(-25161)],#[(-144311),(-119735),(-95159),(-82871),0,(-95159),(-119735),(-156599)]],(-7),(-142775),2^60⟩,⟨EasternCensus.owner71,true,#[#[221184,258048,294912,367031,383415,335433,335433,360009],#[(-54345),(-101961),(-77385),(-52809),(-40521),(-40521),(-36864),0]],(-21),296448,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,16384,16384,0,0,0],#[1088658,1088658,1088658,1088658,1088658,1088658,1098898,1088658]],(-21),1093266,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[18286,0,0,16384,0,0,0,0],#[3950,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-36059),(-146),(-6437),18139,18139,0,(-55589),(-65390)],#[(-41911),(-17335),(-12288),100352,98304,(-12288),0,(-37010)]],(-7),(-20700),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-3803),(-3803),(-3803),0,0,(-9801),(-11849),(-83529)],#[9801,0,3803,3803,3803,3803,(-20773),(-69925)]],(-9),3072,2^60⟩)),((⟨EasternCensus.owner75,false,#[#[10240,20480,10240,0,10240,20480,10240,20480],#[(-10240),0,(-10240),0,12288,0,(-10240),0]],(-14),10240,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-6290),(-16530),(-10240),(-20480),(-10240),0,(-10240),0],#[577536,587776,577536,611913,602843,587776,594066,583826]],(-14),577536,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-992402),(-1264786),(-1291410),(-1289362),(-1289362),(-1291410),(-1264786),(-1291410)],#[1342610,1268882,1297554,1289362,1289362,1291410,1268882,1242258]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[0,28672,0,4096,4096,2048,30720,4096],#[0,(-20480),4096,0,2048,4096,(-18432),4096]],(-14),4096,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[52955,32475,4096,0,(-20480),(-14043),(-34523),(-55003)],#[59099,38619,18139,127122,4096,0,(-20480),(-48859)]],(-14),4096,2^60⟩,⟨EasternCensus.owner77,true,#[#[20480,0,20480,0,20480,40960,75483,95963],#[(-75483),(-40960),(-20480),0,20480,0,20480,0]],(-14),20480,2^60⟩),(⟨EasternCensus.owner78,false,#[#[2048,(-24576),(-24576),(-10240),0,12288,0,12288],#[(-24576),(-12288),(-24576),(-12288),0,12288,12288,0]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-6290),3950,(-8338),(-22528),(-12288),0,10240,0],#[10240,0,10240,22528,39643,20480,6290,18578]],(-14),10240,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[741449,759881,758784,740352,803840,814080,795648,830464],#[(-54199),178322,(-54199),1097,19529,1097,0,18432]],(-14),759881,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-18432),0,(-18432),(-49006),(-67438),(-12142),6290,(-12142)],#[(-6290),(-24722),30574,49006,30574,12142,(-18432),0]],(-14),(-18432),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-1111186),(-1139858),(-1168530),(-1191058),(-1191058),(-1168530),(-1139858),(-1139858)],#[1139858,1139858,1168530,1191058,1191058,1168530,1139858,1111186]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,0,(-22528),(-51200),(-49152),(-26624),2048,198656],#[3950,(-2048),28672,49152,51200,22528,0,0]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[53248,30720,0,(-30720),(-30720),0,30720,55296],#[(-55296),(-30720),6144,30720,30720,0,(-30720),(-53248)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[239470,61440,30720,0,2048,32768,63488,235520],#[(-30720),0,30720,61440,63488,32768,2048,(-22528)]],(-14),63488,2^60⟩),(⟨EasternCensus.owner83,false,#[#[16384,0,(-21870),(-38254),(-33865),(-50249),(-66633),(-88503)],#[0,(-16384),(-38254),(-54638),(-50249),(-66633),(-83017),(-104887)]],(-14),(-88503),2^60⟩,⟨EasternCensus.owner83,true,#[#[141970,163401,179785,241371,251173,267557,288987,305371],#[(-21431),0,16384,38619,87771,104155,125586,141970]],(-14),283940,2^60⟩))
def bank5:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,263315,155648,482011,220160,542720,397312,2150400,164864,3118080,155648,2227200,822126,968705,(-1090706),1600660,180736,903169,946323,588800,(-1141906),4887552,505563,604160,1600658,1502210,(-992402),6974464,256000,1600659,466944,1600658,2124800,6773760,32768,414720,449536,4849664,32768,5152768,32768,1600659,4319232,1600658,32768,7275520,220160,1089683,449536,1048723,32768,1600659,537600,4963328,1600658,1600658,32768,8881152,32768,468992,1577692,1384156],#[0,2815341,1906248,0,1536000,1931410,2856008,0,0,0,890880,600064,602112,890880,1550482,0,1892205,894976,360448,131072,131072,360448,897024,1963738,0,600064,131072,0,0,131072,602112,1536000,1539950,600064,131072,0,0,131072,602112,1546240,1935506,890880,360448,131072,131072,360448,890880,0,0,1550190,890880,600064,602112,890880,1556480,2934783,0,0,1947501,1536000,1546240,1988315,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[7],#[4,8],#[],#[],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[7,21],#[22],#[23],#[],#[25],#[26],#[27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[7],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[7,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091023831727222
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,4974⟩),(7,⟨1,1,12288⟩,⟨1,1,12288⟩),(8,⟨1,1,12288⟩,⟨1,1,5266⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m160,m160,m160,m160,m160,m160,m160,m160,m160,m16,m160,m2,m160,m117,m160,m160,m160,m160,m160,m161,m160,m160,m160,m4,m160,m160,m160,m160,m160,m5,m160,m160,m160,m160,m62,m7,m160,m160,m160,m89,m160,m87,m160,m160,m46,m160,m160,m10,m160,m160,m160,m160,m160,m160,m160,m9,m160,m160,m160,m12,m160,m160,m160,m160]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 4974 #[0,(-17409),(-34818),(-52227),(-69636),(-87045),(-104454),(-121863),(-139272),(-156681)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[52077,43300,26039,17262,15214,21650,4389,10825,17261,0,6436,4389,(-4389),2048,0]) (.straight 1 (-6144) #[0,(-2926),15506,21650]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 5266 #[0,(-18431),(-36862),(-55293),(-73724)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-59685),(-163840),(-155648),(-139264),(-131072),(-114688),(-98304),(-90112),(-73728),(-65536),(-49152),(-32768),(-24576),(-8192),0]) (.tiny #[257609,233033,204508,179931,155355,126830,102253,77677,49152,24576,0,(-28526),(-53102),(-77678),12288]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[0,(-4096),(-4096),(-8192),(-4096),(-4096),(-4096),(-8192),(-8192),(-4096),(-4096),(-8192),(-8192),(-8192),47104]) (.straight 1 0 #[0,(-1246354),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,1088658]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChart9d374111e9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94a5ca4335
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-833),(-595),(-357),(-119),119,357,595,833]),(-83),(-1392),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[3325,2375,1425,475,(-475),(-1425),(-2375),(-3325)]),(-93),2412,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[(-126),(-90),(-54),(-18),18,54,90,126]),(-72),162,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-126),(-90),(-54),(-18),18,54,90,126]),(-70),126,2^60⟩)),((⟨EasternCensus.owner22,false,(Array.replicate 7 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-62),26624,2^60⟩,⟨EasternCensus.owner22,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-50),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[2048,0,(-2048),(-4096),(-6144),(-1061),4023,9106],#[14336,0,(-2048),(-4096),(-6144),(-8192),(-3109),1975],#[(-3529),(-5577),(-7625),(-9673),0,(-26057),(-40393),(-54729)]],(-6),(-5577),2^60⟩,⟨EasternCensus.owner34,true,#[#[41655,35511,29367,34853,17701,4562,(-12590),(-29742)],#[(-745728),(-751872),(-758016),(-752530),(-769682),(-782821),(-799973),(-817125)],#[12288,6144,0,(-6144),(-16384),(-30720),(-47872),(-59109)]],(-16),(-773422),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-30464),(-21760),(-13056),(-4352),4352,13056,21760,30464]),(-39),14592,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-40446),(-28890),(-17334),(-5778),5778,17334,28890,40446]),(-49),76650,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-22337),(-15955),(-9573),(-3191),3191,9573,15955,22337]),(-28),(-2286),2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-8449),(-6035),(-3621),(-1207),1207,3621,6035,8449]),(-35),(-8120),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩),(⟨EasternCensus.owner56,false,#[#[(-108370),(-852654),(-815790),(-787118),(-464905),(-754350),(-750254),(-754350)],#[(-110592),(-65536),(-28672),0,33024,32768,36864,32768]],(-26),(-717486),2^60⟩,⟨EasternCensus.owner56,true,#[#[7351,(-21321),(-17225),(-21321),0,(-30418),(-42706),37],#[9097,4096,0,4096,0,(-12288),(-32768),(-61440)]],(-8),(-17225),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6335),(-4525),(-2715),(-905),905,2715,4525,6335]),(-35),1655,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6335),(-4525),(-2715),(-905),905,2715,4525,6335]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[722,(-2341),(-24210),0,7991,16183,7991,3630],#[(-877733),(-882094),(-890286),(-882094),(-858085),(-849893),(-858085),(-874825)]],(-14),(-874103),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-7790),(-14025),(-5833),(-9335),(-1966),6226,0,(-8192)],#[(-44279),(-52471),(-58697),0,(-43136),(-46638),(-38446),(-3995)]],(-14),(-52471),2^60⟩),(⟨EasternCensus.owner68,false,#[#[70254,94830,(-40960),102336,(-8192),0,24576,32768],#[(-73728),(-49152),(-40960),(-16384),73042,0,24576,32768],#[0,24576,32768,57344,65536,73728,98304,106496]],(-28),65536,2^60⟩,⟨EasternCensus.owner68,true,#[#[124736,100160,91968,67392,69568,34624,24576,0],#[(-124736),(-149312),(-157504),(-182080),(-192128),(-216704),(-224896),(-249472)],#[0,(-25198),(-33390),(-57966),(-68014),(-92590),(-100782),(-125358)]],(-14),(-141742),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-1810),(-1335),0,4096,5431,5431,14866,8576],#[(-12672),(-12672),(-8576),(-7241),(-5431),(-5431),(-4096),0],#[2670,(-4096),0,3145,3145,3145,4480,9490]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[225655,161874,161874,161874,161874,161874,161874,208082],#[17353,0,0,17390,0,0,0,4864]],(-21),165970,2^60⟩),(⟨EasternCensus.owner71,false,#[#[0,26176,50752,63040,63040,50752,26176,42587],#[(-63040),(-36864),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),1536,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-118693),(-81829),(-57253),(-24521),0,(-20389),(-20389),16475],#[(-110592),(-73728),(-36864),(-12288),0,0,0,24576]],(-21),(-18853),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-155273),(-148178),(-152274),(-151031),(-148032),(-145033),(-145033),(-144174)],#[136183,136183,139566,149147,143424,143424,146423,184018],#[(-2999),0,4242,4242,4242,7241,13934,18359]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[37449,37449,37449,34597,34597,34597,34597,31744],#[0,(-34450),(-36352),(-36352),(-36352),(-39205),(-39205),(-39205)],#[7735,0,0,0,(-2853),(-2853),(-2853),(-4754)]],(-21),(-1),2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-45358),(-24576),(-24576),0,0,(-1006),(-33847),(-74706)],#[(-1072704),(-977774),(-1048128),(-1005632),(-1004663),(-1051922),(-1101074),(-1174802)]],(-7),(-1069632),2^60⟩,⟨EasternCensus.owner74,true,#[#[0,0,20306,20306,16119,(-8457),(-35529),(-84681)],#[10953,(-16119),(-20306),161627,0,0,(-24576),(-28169)]],(-9),3072,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[0,(-475),9765,(-475),10039,20279,10331,20571],#[(-21851),(-11611),(-21559),(-11045),(-567),(-11045),(-805),0]],(-14),(-1280),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-2432),(-1481),(-11721),(-5303),4937,(-5303),(-7058)],#[4626,2871,(-7369),2907,9289,(-951),0,(-2432)]],(-14),(-2432),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-5760),20059,(-2615),0,0,(-2615),19913,(-2615)],#[47671,(-19913),6711,0,0,2615,(-16768),74496]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-146),22382,(-146),2615,2615,0,22821,0],#[0,(-22528),0,(-2615),(-2615),146,(-22382),48256]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[34057,18578,1573,(-18907),0,(-7570),8338,38629],#[(-27246),(-6766),9143,45275,20480,0,(-17006),(-32485)]],(-14),1572,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-23863),(-39845),(-19365),0,6418,2130,19136,39616],#[(-63479),(-42999),(-25993),(-30281),(-23863),(-4498),15982,0]],(-14),(-23863),2^60⟩),(⟨EasternCensus.owner78,false,#[#[475,0,50633,0,10514,22802,20096,21047],#[(-21047),(-20096),(-22802),(-10514),0,(-12288),0,2853]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[7058,(-4663),7625,(-4663),1755,14043,1755,0],#[0,(-1755),(-14043),(-1755),4663,(-7625),4663,(-4773)]],(-14),0,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[18432,0,(-18432),(-73728),(-18432),36864,55296,103799],#[(-1232219),(-1213787),(-1158491),(-1084763),(-1084763),(-1103195),(-1158491),(-1176923)]],(-14),(-1158491),2^60⟩,⟨EasternCensus.owner79,true,#[#[90286,39122,20690,(-34606),0,36105,54537,115319],#[(-89143),(-70711),(-34606),130523,18432,0,(-55296),(-73536)]],(-14),(-16174),2^60⟩),(⟨EasternCensus.owner81,false,#[#[187319,(-3145),(-31817),(-59337),(-50633),(-20718),0,6144],#[(-6144),0,32768,50633,59337,35913,3145,20681]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[578057,368009,339337,317522,317522,345189,373861,567378],#[13440,0,37376,56338,56338,34523,5851,2761]],(-14),373860,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[42423,35383,4663,(-25911),(-22912),7808,38528,69248],#[(-69248),(-38528),(-7808),22912,25911,0,(-35383),(-42423)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[27666,0,(-30574),(-61294),(-61294),(-30574),146,11282],#[(-11282),(-146),30574,61294,61294,30574,0,(-27666)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[131072,114688,65536,49152,0,16384,0,(-12910)],#[12910,0,(-16384),0,(-8192),(-65536),(-81920),(-131072)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-740855),(-761335),(-744951),(-761335),(-712183),(-695799),(-679415),(-663031)],#[(-857399),(-841015),(-824631),(-756919),(-746871),(-775479),(-759095),(-771447)]],(-14),(-1520430),2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,141832,255781,161792,516982,213686,537240,397560,2150400,167580,3118080,158364,2227200,840056,1049179,161079,516984,75712,516985,929710,589303,145408,4887552,447881,622436,910704,1459120,516984,6974464,203318,516984,465682,516982,2124800,6773760,32768,516985,448274,4849664,32768,5152768,32768,993071,516985,313197,32768,7275520,213686,1117130,448704,1016898,32768,516986,543586,4963328,516983,471937,32768,8881152,32768,464987,516984,516984],#[0,2850800,1911098,0,1523859,1920302,2881177,0,0,0,888447,596115,596115,885597,1525194,0,1927005,893731,355017,131072,131072,355017,889692,1960631,0,596115,131072,0,0,131072,596261,1527061,1546442,599114,131072,0,0,131072,604964,1539385,1955784,897589,360448,131072,131072,360448,892839,0,0,1547922,898687,599260,599260,895837,1558584,2954278,0,2862772,1959880,1550685,1557103,1969089,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank14,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[],#[11],#[],#[13],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302627786122067967,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211907583094
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,238⟩,⟨1,1,(-950)⟩),(4,⟨1,1,36⟩,⟨1,1,36⟩),(5,⟨1,1,4096⟩,⟨1,1,0⟩),(7,⟨1,1,8704⟩,⟨1,1,11556⟩),(8,⟨1,1,12288⟩,⟨1,1,6382⟩),(9,⟨1,1,2414⟩,⟨1,1,0⟩),(11,⟨1,1,1810⟩,⟨1,1,0⟩),(13,⟨1,1,1810⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40 ∧ s≠57) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 ∧ s≠57 → chart.extra 44 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m162,m162,m162,m162,m162,m162,m162,m162,m162,m16,m162,m2,m162,m117,m162,m162,m162,m162,m162,m163,m162,m162,m162,m4,m162,m162,m162,m162,m162,m5,m162,m162,m162,m162,m62,m7,m162,m162,m162,m89,m162,m87,m162,m162,m164,m162,m162,m10,m162,m162,m162,m162,m162,m162,m162,m9,m162,m162,m162,m12,m162,m162,m162,m162]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 238 #[0,(-833),(-1666),(-2499),(-3332),(-4165),(-4998),(-5831),(-6664),(-7497),(-8330),(-9163),(-9996),(-10829),(-11662)]) (.straight 1 (-950) #[0,3325,6650,9975,13300,16625,19950,23275,26600,29925,33250,36575,39900,43225,46550]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 36 #[0,(-126),(-252),(-378),(-504),(-630),(-756),(-882),(-1008),(-1134)]) (.straight 1 36 #[0,(-126),(-252),(-378),(-504),(-630),(-756),(-882),(-1008),(-1134)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344),(-71680),(-86016),(-100352)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers22,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[16384,2048,0,(-2048),(-4096),(-6144),(-8192),(-10240),(-12288),(-14336),(-9253),(-4170),914,5997,11081]) (.tiny #[(-704073),(-710217),(-716361),(-722505),(-728649),(-741166),(-758318),(-775470),(-781614),(-787758),(-782272),(-799424),(-812563),(-829715),(-846867)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 8704 #[0,(-30464),(-60928),(-91392),(-121856),(-152320)]) (.straight 1 11556 #[0,(-40446),(-80892),(-121338),(-161784),(-202230)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 6382 #[0,(-22337),(-44674),(-67011),(-89348)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 2414 #[0,(-8449),(-16898),(-25347),(-33796),(-42245),(-50694)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1810 #[0,(-6335),(-12670),(-19005),(-25340),(-31675)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1810 #[0,(-6335),(-12670),(-19005),(-25340)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-3474),21102,(-114688),(-90112),(-81920),(-73728),(-49152),(-40960),(-16384),(-8192),0,24576,32768,57344,65536]) (.tiny #[0,(-24576),(-49152),(-57344),(-81920),(-91968),(-116544),(-124736),(-149312),(-157504),(-182080),(-192128),(-216704),(-224896),(-249472)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-14482),(-14482),(-14007),(-12672),(-8576),(-7241),(-7241),(-5431),(-4096),0,0,1335,3145,4480,8576]) (.straight 1 0 #[0,0,161874,161874]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[(-19090),(-19090),(-16091),(-16091),(-14848),(-11849),(-8850),(-8850),(-7991),(-4608),(-1609),(-1609),(-750),2249,39844]) (.tiny #[37449,2999,1097,1097,147,(-1756),(-1756),(-1756),(-4608),(-4608),(-4608),(-4608),(-7461),(-7461),(-7461)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart94a5ca4335
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,32,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[1057,755,453,151,(-151),(-453),(-755),(-1057)]),(-72),(-1359),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),7168,2^60⟩),(⟨EasternCensus.owner22,false,(Array.replicate 7 #[(-3164),(-2260),(-1356),(-452),452,1356,2260,3164]),(-54),2260,2^60⟩,⟨EasternCensus.owner22,true,(Array.replicate 7 #[630,450,270,90,(-90),(-270),(-450),(-630)]),(-56),(-630),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[4987,2494,0,30298,31383,(-7035),(-9752),(-12023)],#[4542,37605,0,(-2494),(-4987),(-7481),(-9752),(-12246)],#[15673,13179,11131,70536,6144,0,(-10240),(-24576)]],(-6),17720,2^60⟩,⟨EasternCensus.owner34,true,#[#[5560,542,(-4475),(-9493),(-14511),(-19528),0,(-29563)],#[35123,30106,25088,20070,15053,10035,5018,0],#[(-16902),(-21920),(-26937),(-31955),(-36972),(-41990),(-47008),0]],(-16),(-19330),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-3794),(-2710),(-1626),(-542),542,1626,2710,3794]),(-39),3162,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-3794),(-2710),(-1626),(-542),542,1626,2710,3794]),(-49),8582,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-24948),(-17820),(-10692),(-3564),3564,10692,17820,24948]),(-28),(-3032),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-3794),(-2710),(-1626),(-542),542,1626,2710,3794]),(-35),(-2800),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩)),((⟨EasternCensus.owner56,false,#[#[(-205463),(-193175),(-189079),96919,0,(-225943),(-254615),(-291479)],#[(-16384),(-4096),0,(-4096),(-361),(-11144),(-65536),(-102400)]],(-18),(-291479),2^60⟩,⟨EasternCensus.owner56,true,#[#[0,(-4096),309417,13011,(-16384),(-12288),0,4096],#[(-46622),(-34334),(-30238),12059,(-30238),(-42526),0,(-42526)]],(-14),(-42526),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-3794),(-2710),(-1626),(-542),542,1626,2710,3794]),(-35),2018,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-3794),(-2710),(-1626),(-542),542,1626,2710,3794]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[10541,0,(-24576),(-32768),(-8192),0,0,18131],#[(-32768),(-24576),(-24576),0,8192,0,(-8192),(-32768)]],(-14),(-24576),2^60⟩,⟨EasternCensus.owner67,true,#[#[11565,7951,0,(-12107),(-10180),17348,9397,10963],#[(-3012),(-1446),9939,83848,85775,27287,0,(-3614)]],(-14),7951,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-40960),(-32768),(-24576),0,8192,16384,24576,32768],#[40960,49152,57344,81920,90112,98304,106496,114688],#[0,8192,16384,24576,49152,57344,65536,73728]],(-28),147456,2^60⟩,⟨EasternCensus.owner68,true,#[#[59874,39916,19958,0,(-19958),(-39916),(-59874),17147],#[139706,119748,99790,79832,59874,39916,19958,0],#[139706,119748,99790,161752,59874,39916,19958,0]],(-14),187814,2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-6807),(-6807),(-5451),(-4096),(-2741),(-2741),(-1385),(-30)],#[0,0,1355,2711,4066,4066,5421,65428],#[(-5421),(-5421),(-4066),13053,15041,(-1355),0,8493]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,(-271),(-542),0,(-271)],#[813,542,271,2680,542,271,0,56724],#[636085,544274,544003,556966,558712,544003,543732,543732]],(-21),548099,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-320819),(-296243),(-271667),(-259379),(-255982),(-271667),(-296243),(-297707)],#[(-24576),0,24576,36864,82522,24576,0,(-36864)]],(-7),(-282419),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-80083),(-50495),(-25919),32346,39111,0,0,0],#[(-73728),(-36864),(-12288),144119,0,0,0,13631]],(-21),1536,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-7168),(-5783),(-3795),(-3795),(-2530),0,0,0],#[0,(-29347),(-29226),(-14770),(-25973),(-25973),(-23444),(-22179)],#[(-5783),4578,(-1988),(-1988),0,1385,9999,8132]],(-21),(-27149),2^60⟩,⟨EasternCensus.owner72,true,#[#[(-118374),(-118374),(-117411),(-117411),(-116929),(-116929),(-116447),(-116447)],#[118374,1446,0,482,482,482,1446,20492],#[(-482),(-482),1253,0,1747,964,964,1446]],(-21),(-112321),2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-47556),(-22980),0,24576,24576,0,(-49152),(-41231)],#[(-659727),(-635151),(-612171),(-587595),(-499592),(-612171),(-522842),(-660992)]],(-7),(-632079),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-44905),19667,0,7108,7770,6355,(-10481),(-67373)],#[753,0,7108,144203,144866,52013,27437,(-21715)]],(-9),10180,2^60⟩),(⟨EasternCensus.owner75,false,#[#[3915,(-2952),7288,(-904),0,10240,0,10240],#[(-2952),7288,(-2952),7288,8192,0,10240,5481]],(-14),7288,2^60⟩,⟨EasternCensus.owner75,true,#[#[13493,10963,37274,(-1747),0,10240,0,5060],#[(-5060),0,(-10240),2048,1747,(-8493),(-10963),(-13493)]],(-14),0,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-5301),17227,(-5301),0,0,(-723),21805,(-723)],#[(-13914),(-89160),(-65307),(-67355),(-67355),(-62054),(-84582),0]],(-14),(-67355),2^60⟩,⟨EasternCensus.owner76,true,#[#[0,27588,0,4698,4698,3976,26504,3976],#[101858,(-80486),(-57958),(-58681),(-58199),(-53742),(-76511),0]],(-14),(-53983),2^60⟩),(⟨EasternCensus.owner77,false,#[#[496128,516608,537088,516608,537088,548774,569254,589734],#[(-73126),(-52646),(-32166),(-20480),0,(-20480),0,20480]],(-14),516608,2^60⟩,⟨EasternCensus.owner77,true,#[#[30226,9746,(-10373),(-1928),0,(-9349),10650,47465],#[(-40478),(-19998),0,(-9349),(-7421),1024,(-19095),(-39575)]],(-14),(-9349),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[5963,14456,35720,(-904),0,12288,0,12288],#[(-12288),0,(-12288),2590,3795,(-11384),(-14456),(-3855)]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[18131,5843,10541,(-1747),0,33057,0,7108],#[(-30359),(-4337),(-35539),(-21203),(-21504),(-33792),(-29094),(-41382)]],(-14),(-23251),2^60⟩),(⟨EasternCensus.owner79,false,#[#[20962,0,(-55296),(-18131),(-17227),1205,19637,38069],#[0,18432,36864,55296,74933,93365,74933,19637]],(-14),38069,2^60⟩,⟨EasternCensus.owner79,true,#[#[97581,71078,52646,0,18432,94148,92160,102039],#[(-9879),0,55296,73728,92160,73728,21082,2650]],(-14),92160,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-334854),(-532980),(-560327),(-580686),(-579602),(-557074),(-528402),(-529920)],#[529920,528402,557074,579602,580686,560327,532980,543834]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-2783),0,(-19034),(-47706),(-47224),(-24696),3976,203366],#[104641,(-3976),27588,47224,47706,19034,0,2783]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[202945,29395,0,(-28552),(-27467),3253,33973,216859],#[3084,26142,56862,87582,88666,60115,30720,0]],(-14),60114,2^60⟩,⟨EasternCensus.owner82,true,#[#[21793,0,(-27226),(-57946),(-57464),(-26744),3976,34696],#[(-34696),(-3976),26744,57464,57946,27226,0,(-21793)]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[47971,31587,15203,0,(-16384),(-52200),(-68584),(-84968)],#[84968,68584,52200,35816,0,(-15203),(-31587),(-47971)]],(-14),0,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-16384),0,16384,81920,94449,65536,93931,110315],#[(-44779),(-16384),0,(-16384),78065,49152,81167,93931]],(-14),65536,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256213,157274,485436,186548,546419,396770,2150400,166490,3118080,157274,2227200,843705,981363,152909,990287,66367,990286,931557,590715,149384,4887552,990289,618363,900867,1360369,(-379018),6974464,199741,1549667,466402,364935,2124800,6773760,32768,388024,448994,4849664,32768,5152768,32768,997276,1430156,186947,32768,7275520,186548,1040070,990286,990289,32768,1891936,534274,4963328,509759,990286,32768,8881152,32768,524890,990288,1529321],#[0,2848359,1925675,1532459,1534206,1942481,2881217,0,0,0,888712,597052,597534,888712,1543783,0,1928326,890338,357736,131072,131072,357196,889796,1973284,0,597052,131072,0,0,131072,601028,1537702,0,598137,131072,0,0,131072,602112,1539690,1931578,893049,360448,131072,131072,360448,893049,0,0,1547758,894133,601630,602112,894614,1568840,3003524,0,2862270,1950366,1546374,1548120,1967176,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197923839,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206207612615806
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-302)⟩,⟨1,1,2048⟩),(5,⟨1,1,904⟩,⟨1,1,(-180)⟩),(7,⟨1,1,1084⟩,⟨1,1,1084⟩),(8,⟨1,1,12288⟩,⟨1,1,7128⟩),(9,⟨1,1,1084⟩,⟨1,1,0⟩),(11,⟨1,1,1084⟩,⟨1,1,0⟩),(13,⟨1,1,1084⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 → chart.extra 44 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m165,m165,m165,m165,m165,m165,m165,m165,m165,m6,m165,m2,m165,m117,m165,m165,m165,m165,m165,m166,m165,m165,m165,m4,m165,m165,m165,m165,m165,m5,m165,m165,m165,m165,m62,m7,m165,m165,m165,m89,m165,m87,m165,m165,m167,m165,m165,m10,m165,m165,m165,m165,m165,m165,m165,m9,m165,m165,m165,m12,m165,m165,m165,m165]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-302) #[0,1057,2114,3171,4228,5285,6342,7399,8456,9513]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 904 #[0,(-3164),(-6328),(-9492),(-12656),(-15820),(-18984),(-22148)]) (.straight 1 (-180) #[0,630,1260,1890,2520,3150,3780,4410]) rfl rfl rfl EasternCensus.covers22,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[9529,7036,4542,2493,0,(-2494),(-5210),(-7481),(-9752),(-12246),(-14739),(-17233),(-19504),(-21998),(-24269)]) (.tiny #[40683,35665,30648,25630,20612,15595,10577,5559,542,(-4476),(-9493),(-14511),(-19528),(-24545),(-29563)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1084 #[0,(-3794),(-7588),(-11382),(-15176),(-18970)]) (.straight 1 1084 #[0,(-3794),(-7588),(-11382),(-15176),(-18970)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 7128 #[0,(-24948),(-49896),(-74844),(-99792)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 1084 #[0,(-3794),(-7588),(-11382),(-15176),(-18970),(-22764)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1084 #[0,(-3794),(-7588),(-11382),(-15176),(-18970)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1084 #[0,(-3794),(-7588),(-11382),(-15176)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[0,8192,16384,24576,32768,57344,65536,73728,81920,90112,114688,122880,131072,139264,147456]) (.straight 1 (-19958) #[0,59874,199580,339286]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-6807),(-6807),(-6807),(-5452),(-4096),(-2741),(-2741),(-1386),(-30),1325,1325,2680,4036,5391,65398]) (.tiny #[813,542,271,271,271,271,0,(-271),0,0,(-271),(-542),0,(-271),56453]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-7168),(-36515),(-36394),(-35009),(-33142),(-33141),(-31756),(-29768),(-29768),(-29226),(-25974),(-25973),(-25973),(-23444),(-22179)]) (.tiny #[0,(-116928),(-118374),(-118374),(-117892),(-117892),(-117892),(-116929),(-116929),(-116447),(-116447),(-115965),(-115965),(-115001),(-95955)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137609+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7f71e82605
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,24,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[4473,3195,1917,639,(-639),(-1917),(-3195),(-4473)]),(-72),(-5751),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-6979),(-4985),(-2991),(-997),997,2991,4985,6979]),(-70),6979,2^60⟩),(⟨EasternCensus.owner29,false,(Array.replicate 8 #[(-5012),(-3580),(-2148),(-716),716,2148,3580,5012]),(-62),4296,2^60⟩,⟨EasternCensus.owner29,true,(Array.replicate 8 #[1673,1195,717,239,(-239),(-717),(-1195),(-1673)]),(-56),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[(-183855),(-185903),(-188352),(-158248),(-194006),(-196833),(-199659),(-163808)],#[(-1146232),(-1149059),(-1151886),(-1154336),(-1156384),(-1159210),(-1162037),(-1164864)],#[0,(-2048),(-4498),(-6546),(-10151),(-16295),(-26535),(-40871)]],(-6),(-1338191),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-57852),(-67131),(-73275),(-83515),(-83515),(-104249),(-113529),(-102439)],#[57852,48572,39293,30013,20734,11454,0,(-10240)],#[(-1522028),(-1536364),(-1542508),(-1551787),(-1562027),(-1572267),(-1582761),(-1574386)]],(-16),(-1611688),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-11711),(-8365),(-5019),(-1673),1673,5019,8365,11711]),(-39),6555,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-13160),(-9400),(-5640),(-1880),1880,5640,9400,13160]),(-49),25976,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19859),(-14185),(-8511),(-2837),2837,8511,14185,19859]),(-28),(-1578),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-5012),(-3580),(-2148),(-716),716,2148,3580,5012]),(-35),(-4192),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩)),((⟨EasternCensus.owner58,false,#[#[(-1354),5820,(-1354),5820,9916,5820,0,(-4096)],#[614300,9916,5820,9916,289158,9916,17090,0],#[(-1354),(-5450),(-11270),(-4096),0,(-4096),0,15120]],(-26),(-1354),2^60⟩,⟨EasternCensus.owner58,true,#[#[43575,29101,25005,20480,8192,4096,0,(-4525)],#[38150,33625,29529,31918,20909,8621,4525,0],#[17241,12717,8621,4525,0,(-12288),(-16384),(-20480)]],(-14),50437,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-5012),(-3580),(-2148),(-716),716,2148,3580,5012]),(-35),1844,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-5012),(-3580),(-2148),(-716),716,2148,3580,5012]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-612328),(-627757),(-652333),(-639877),(-615301),(-607109),(-601438),(-602304)],#[(-50029),26894,(-45224),(-16338),(-8192),0,(-8192),(-32768)]],(-14),(-652333),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-7717),3181,(-16347),(-8669),(-8192),0,8192,8177],#[(-84141),(-84156),(-75964),(-8146),0,(-59616),(-67808),(-24576)]],(-14),(-75964),2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-869237),(-848414),(-759887),(-682957),(-791070),(-782878),(-762054),(-753862)],#[(-107183),(-66466),(-78167),(-53591),(-29015),(-20823),0,8192],#[(-29015),(-8192),0,24576,49152,57344,78167,86359]],(-28),(-774686),2^60⟩,⟨EasternCensus.owner68,true,#[#[93107,83418,58842,36640,24576,0,(-22202),(-34266)],#[37251,15050,(-9526),(-19216),0,(-68368),(-78058),(-102634)],#[81043,58842,34266,60176,0,(-24576),(-34266),(-58842)]],(-14),57507,2^60⟩),(⟨EasternCensus.owner70,false,#[#[1432,15152,2864,5728,7159,7159,8591,10023],#[42594,(-5728),(-2864),(-1432),0,0,1432,4296],#[202,(-7159),(-4296),(-2864),(-1432),(-1432),0,2864]],(-21),4095,2^60⟩,⟨EasternCensus.owner70,true,#[#[390806,126668,126668,126668,126668,126668,126668,126668],#[(-130764),(-130764),(-130764),(-130764),(-130764),(-130764),(-130764),(-80056)],#[17146,0,0,0,0,0,0,9748]],(-21),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-49152),(-24576),0,12288,23914,0,(-24576),(-12829)],#[(-141344),(-116768),(-92192),0,(-79904),(-92192),(-116768),(-153632)]],(-7),(-127520),2^60⟩,⟨EasternCensus.owner71,true,#[#[0,26012,62876,127344,144292,99740,99740,124316],#[(-40867),(-61440),(-36864),161297,0,0,0,36864]],(-21),101276,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-7159),(-5728),(-2864),(-2864),(-1432),0,0,2864],#[0,(-23746),(-20882),(-19450),(-18018),(-18018),(-16586),20047],#[(-2864),(-1432),0,2864,2864,4296,21510,17183]],(-21),(-16274),2^60⟩,⟨EasternCensus.owner72,true,#[#[285498,285498,285498,285498,285498,285498,285498,285498],#[0,0,0,0,0,0,0,26132],#[(-280322),(-290106),(-290106),(-290106),(-290106),(-290106),(-290106),(-289152)]],(-21),0,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-49152),(-24576),(-24576),0,0,(-24576),(-73728),(-147456)],#[(-49152),(-24576),(-24576),0,0,(-24576),(-73728),(-62550)]],(-7),(-46080),2^60⟩,⟨EasternCensus.owner74,true,#[#[2026,2026,9434,37770,34010,24576,0,(-29778)],#[(-1352535),(-1361969),(-1337393),(-1223615),(-1329985),(-1329985),(-1354561),(-1403713)]],(-9),(-1324887),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-341945),(-361135),(-354311),(-364551),(-354974),(-344734),(-334494),(-324254)],#[(-30720),(-20480),(-10240),0,10856,(-662),6161,(-4079)]],(-14),(-354974),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),10094,(-30481),(-22813),(-12573),(-8060),2180],#[(-781771),(-771531),(-767019),(-754784),(-749110),(-759350),(-769352),(-779592)]],(-14),(-779592),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[(-22528),0,(-19664),(-17200),(-15768),(-19664),2864,(-19664)],#[19664,(-2864),19664,15768,17200,22942,0,85785]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[96362,118890,98812,101690,102708,98812,121340,98812],#[(-38658),(-121340),(-98812),(-102708),(-101690),(-98812),(-118890),(-46056)]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[21912,1432,21912,1432,0,20480,19124,39604],#[(-38172),(-17692),(-19048),1432,22662,(-20480),0,(-20480)]],(-14),1432,2^60⟩,⟨EasternCensus.owner77,true,#[#[43507,(-15512),(-35992),5574,13720,0,(-879),38018],#[(-934147),(-913667),(-914546),(-928266),(-899034),(-878554),(-899034),(-919514)]],(-14),(-914546),2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-398027),(-404487),(-392199),(-404487),(-394910),(-382622),(-379673),(-380335)],#[(-2287),(-2949),0,12288,21866,9578,21866,24354]],(-14),(-382622),2^60⟩,⟨EasternCensus.owner78,true,#[#[14336,0,12288,0,7668,19956,14129,16516],#[(-16516),(-14129),(-19956),(-3626),2048,(-12288),0,(-12288)]],(-14),0,2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-18432),0,(-18432),(-20123),(-10545),7887,26319,54556],#[0,18432,36864,55296,148383,63183,44751,63183]],(-14),44751,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-591346),(-597782),(-616214),(-650454),(-632022),(-613590),(-595158),(-572649)],#[(-14620),3812,22244,40676,59108,40676,6436,0]],(-14),(-591346),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[(-12057),0,(-17602),(-36435),(-35004),(-14738),2864,211528],#[(-23746),(-17602),0,20266,21698,2864,(-14738),(-2681)]],(-14),(-14738),2^60⟩,⟨EasternCensus.owner81,true,#[#[15632,14738,0,(-21698),(-20680),0,17188,8233],#[(-196755),(-205710),(-188522),(-167842),(-166824),(-188522),(-203260),(-204153)]],(-14),(-188522),2^60⟩),(⟨EasternCensus.owner82,false,#[#[183490,17602,0,(-27854),(-25594),2864,20465,51185],#[(-2864),27856,45458,73916,76175,48322,30720,0]],(-14),48321,2^60⟩,⟨EasternCensus.owner82,true,#[#[40208,14738,0,(-29890),(-28872),0,18016,33637],#[(-63527),(-47905),(-29890),(-1018),0,(-29890),(-44627),(-70097)]],(-14),(-29890),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[(-1067523),(-1083907),(-1101000),(-1113027),(-1137603),(-1181334),(-1197718),(-1215072)],#[50121,33737,16384,0,(-43731),(-63951),(-80335),(-97427)]],(-14),(-1164951),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,29865,46249,62633,80057,96441,126046,142430],#[0,29605,45989,63413,79797,96181,126046,142430]],(-14),142430,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,257326,158513,228453,193955,536075,396180,625411,167012,3118080,157796,2227200,228453,228454,289476,228455,470226,1299027,957249,228452,228452,4887552,449404,228452,228455,1425459,179207,6974464,215240,228453,465812,228452,2124800,6773760,32768,393422,448404,4849664,32768,5152768,32768,228453,1341126,228452,32768,7275520,193955,228455,444825,1033644,32768,228456,537237,4963328,228452,228452,32768,8881152,32768,467359,228456,1467797],#[0,2842972,1910183,1526578,1526578,1923833,2869180,0,0,0,888432,597816,598834,888432,1528010,0,1912230,891296,356152,131072,131072,356152,891296,1968451,0,597816,131072,0,0,131072,600266,1533261,1542092,599248,131072,0,0,131072,602526,1544270,1922270,894160,360448,131072,131072,360448,894160,0,0,1558865,895592,600680,601698,895592,1561486,2950826,0,2872403,1954375,1546626,1554294,1968729,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584311,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197923839,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211907583102
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1278)⟩,⟨1,1,1994⟩),(5,⟨1,1,1432⟩,⟨1,1,(-478)⟩),(7,⟨1,1,3346⟩,⟨1,1,3760⟩),(8,⟨1,1,12288⟩,⟨1,1,5674⟩),(9,⟨1,1,1432⟩,⟨1,1,0⟩),(11,⟨1,1,1432⟩,⟨1,1,0⟩),(13,⟨1,1,1432⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40) → (i=9 → s≠3 ∧ s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 → chart.extra 44 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠3 ∧ s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m168,m168,m168,m168,m168,m168,m168,m168,m168,m169,m168,m2,m168,m117,m168,m168,m168,m168,m168,m138,m168,m168,m168,m4,m168,m168,m168,m168,m168,m5,m168,m168,m168,m168,m62,m7,m168,m168,m168,m89,m168,m87,m168,m168,m170,m168,m168,m10,m168,m168,m168,m168,m168,m168,m168,m9,m168,m168,m168,m12,m168,m168,m168,m168]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1278) #[0,4473,8946,13419,17892,22365,26838,31311,35784,40257]) (.straight 1 1994 #[0,(-6979),(-13958),(-20937),(-27916),(-34895),(-41874),(-48853),(-55832),(-62811)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1432 #[0,(-5012),(-10024),(-15036),(-20048),(-25060),(-30072),(-35084),(-40096)]) (.straight 1 (-478) #[0,1673,3346,5019,6692,8365,10038,11711,13384]) rfl rfl rfl EasternCensus.covers29,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-1330087),(-1332914),(-1335741),(-1338191),(-1340239),(-1343065),(-1345892),(-1348719),(-1351545),(-1353995),(-1356043),(-1358870),(-1361697),(-1364523),(-1328672)]) (.tiny #[0,(-9280),(-18559),(-27839),(-37118),(-46398),(-57852),(-68092),(-77371),(-83516),(-93755),(-104249),(-114489),(-123769),(-112679)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 3346 #[0,(-11711),(-23422),(-35133),(-46844),(-58555)]) (.straight 1 3760 #[0,(-13160),(-26320),(-39480),(-52640),(-65800)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 5674 #[0,(-19859),(-39718),(-59577),(-79436)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 1432 #[0,(-5012),(-10024),(-15036),(-20048),(-25060),(-30072)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[612946,8562,4466,8562,4466,8562,15736,(-1354),5820,(-1354),5820,9916,5820,0,(-4096)]) (.tiny #[81725,67251,62726,58630,46342,41817,37721,33625,29100,16813,12717,8192,4096,0,(-4525)]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 1432 #[0,(-5012),(-10024),(-15036),(-20048),(-25060)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1432 #[0,(-5012),(-10024),(-15036),(-20048)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-976420),(-955597),(-947404),(-926581),(-902005),(-890061),(-869237),(-861045),(-840222),(-832029),(-807453),(-782878),(-774686),(-753862),(-745670)]) (.tiny #[130358,108157,83581,73891,49316,24739,15049,(-9527),(-31728),(-43792),(-68368),(-90570),(-102634),(-124836),(-136900)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[44026,(-4296),(-1432),(-2864),0,1431,1431,2863,4295,7159,7159,8591,10023,11455,14319]) (.straight 1 0 #[0,126668,(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-7159),(-30905),(-29474),(-26610),(-26610),(-25178),(-23746),(-23746),(-20882),(-19450),(-18018),(-18018),(-16586),(-13722),22911]) (.straight 1 0 #[0,285498,285498,(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137610+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart7f71e82605
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta82cc52c6d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,32,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),7168,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-987),(-7131),(-12946),(-18761),(-24576),(-18597),(-12617),(-329)],#[17445,11630,5815,0,(-5815),(-11630),(-5650),329],#[5486,0,(-6144),(-11959),(-18103),(-24247),(-34487),(-48823)]],(-6),403,2^60⟩,⟨EasternCensus.owner34,true,#[#[26514,20370,14226,8082,1938,(-8302),(-14446),(-20590)],#[(-26514),(-32658),(-38802),0,(-51090),(-61330),(-67474),(-73618)],#[20480,2048,0,(-6144),(-16384),(-22528),(-32768),(-30720)]],(-16),(-49152),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19712),(-14080),(-8448),(-2816),2816,8448,14080,19712]),(-28),(-1536),2^60⟩),(⟨EasternCensus.owner56,false,#[#[623104,90112,94208,356864,77824,57344,28672,0],#[(-20480),(-8192),(-4096),0,(-20480),(-40960),(-69632),(-98304)]],(-18),(-4096),2^60⟩,⟨EasternCensus.owner56,true,#[#[14336,(-30208),(-26112),(-19968),(-20480),(-16384),(-4096),0],#[(-535040),(-522752),(-518656),(-514560),(-513024),(-508928),(-504832),(-508928)]],(-14),(-535040),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[16384,0,(-8192),(-20992),3584,11776,8192,16384],#[(-16384),71680,(-11776),20992,20992,353463,0,(-8192)]],(-14),0,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-353792),(-345600),(-353792),(-353792),(-353792),(-340992),(-332800),(-340992)],#[(-946688),(-954880),(-942080),(-866816),(-859136),(-923648),(-942080),(-896000)]],(-14),(-1287680),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-129682),(-123758),(-117833),(-60928),0,(-97792),(-82432),(-74240)],#[0,15360,23552,29477,35401,43593,49518,55442],#[(-43593),(-28233),(-20041),(-11849),(-5705),0,5925,11849]],(-28),(-62391),2^60⟩,⟨EasternCensus.owner68,true,#[#[91136,74240,57344,40448,40448,0,(-16896),(-33792)],#[(-91136),(-108032),(-124928),(-141824),(-158720),(-182272),(-199168),(-216064)],#[(-847982),(-864878),(-881774),(-849518),(-914542),(-939118),(-956014),(-972910)]],(-14),(-981614),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[51529,0,0,0,6144,0,0,0],#[9033,0,0,0,0,0,0,16713]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-146615),(-146615),(-146615),(-146615),(-146615),(-146615),(-134327),(-146615)],#[200192,142519,142519,148663,142519,142519,142519,194048],#[16713,0,0,0,7680,0,0,16713]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-96549),(-59685),(-35109),(-22821),(-22821),0,(-59685),(-79433)],#[(-149614),(-112750),(-88174),7680,0,(-88174),(-112750),(-103497)]],(-7),(-170899),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-122880),(-73728),(-36864),(-12288),0,0,0,5047],#[(-1234139),(-1261824),(-1237248),(-1224960),(-1219913),(-1219913),(-1219913),(-1170761)]],(-21),(-1218377),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,211273],#[0,0,0,0,0,0,0,0],#[(-4608),0,(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[28489,28489,28489,28489,28489,28489,28489,28489],#[(-33097),(-33097),(-33097),(-14665),(-33097),(-33097),(-33097),0],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-73728),(-49152),(-24576),0,0,(-24576),(-73728),(-66048)],#[(-24576),0,24576,49152,72009,24576,(-24576),(-24576)]],(-7),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-73728),(-72777),(-48201),(-7680),0,0,(-19968),(-73728)],#[(-49152),(-25527),(-951),123977,123977,24576,0,27392]],(-9),(-46080),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[(-4608),0,10240,0,0,10240,0,3072],#[(-3072),0,(-10240),0,0,(-10240),0,18944]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-4608),(-7168),2560,(-7680),0,10240,0,(-4608)],#[0,(-4608),(-14848),(-4608),3072,(-7168),2560,0]],(-14),(-4608),2^60⟩),(⟨EasternCensus.owner76,false,#[#[301385,28672,0,2048,2048,0,28672,51200],#[(-51200),(-22528),0,(-2048),(-2048),0,(-22528),(-51200)]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[299337,20480,(-2048),0,0,(-2048),26624,299337],#[(-51200),(-22528),0,(-2048),(-2048),0,(-22528),53577]],(-14),(-2048),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[33280,(-50688),(-30208),(-32768),(-12288),0,20480,40960],#[(-93184),(-72704),(-52224),(-39936),(-19456),(-22016),(-1536),0]],(-14),(-52224),2^60⟩,⟨EasternCensus.owner77,true,#[#[130560,72887,43703,23223,64512,52407,72887,110080],#[(-70144),(-49664),(-29184),(-20480),0,(-20480),(-40960),(-70144)]],(-14),23223,2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-3072),(-9728),2560,(-9728),(-9728),2560,0,4608],#[(-2048),2560,0,12288,14336,0,12288,22016]],(-14),2560,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-97280),(-111616),(-66377),(-111616),(-103936),(-91648),(-103936),(-97280)],#[(-14336),(-7680),(-19968),(-5632),0,(-12288),0,(-12288)]],(-14),(-111616),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[57344,18432,0,(-18432),(-4608),13824,26624,57344],#[(-8192),10240,23040,41472,55296,36864,18432,0]],(-14),36864,2^60⟩,⟨EasternCensus.owner79,true,#[#[43520,25088,6656,0,(-30208),25088,43520,61952],#[(-61952),(-43520),11776,175616,11776,(-6656),(-25088),(-43520)]],(-14),0,2^60⟩),(⟨EasternCensus.owner81,false,#[#[354853,357230,334702,306030,306030,328558,357230,354853],#[2377,0,28672,51200,51200,22528,0,2377]],(-14),357230,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,2377,(-26295),(-48823),(-48823),(-26295),2377,0],#[0,(-2377),26295,48823,48823,26295,(-2377),0]],(-14),0,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[539831,517632,486912,456192,456192,486912,517632,692041],#[(-83639),(-61440),(-30720),0,0,(-30720),(-61440),(-83639)]],(-14),456192,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-174409),(-205129),(-235849),(-235849),(-205129),(-174409),(-152210)],#[0,22199,52919,83639,83639,52919,22199,0]],(-14),(-152210),2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-800439),(-816823),(-833207),(-830610),(-846994),(-846665),(-863049),(-879433)],#[0,(-16384),(-32768),(-32439),(-48823),(-46226),(-62610),(-78994)]],(-14),(-879433),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,28087,44471,110007,110007,126391,154478,171630],#[0,28087,44471,60855,125879,126391,154478,171630]],(-14),170862,2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256000,155648,491776,183296,541623,397312,2150400,164864,3118080,155648,2227200,505015,917431,4937,1160631,211785,1247415,896695,581815,145408,4887552,505015,505015,874167,1420068,505015,6974464,505015,505016,466944,505015,586423,6773760,32768,381623,449536,4849664,32768,5152768,32768,1004215,505015,305152,32768,7275520,183296,505015,449536,1029815,32768,505015,535223,4963328,505015,458423,32768,8881152,32768,458423,1607424,505015],#[0,2851145,1921865,1538377,1538377,1940297,2876672,0,0,0,890880,602112,602112,890880,1542985,0,1921865,890880,360448,131072,131072,360448,890880,1978368,1538377,602112,131072,0,0,131072,602112,1538377,0,602112,131072,0,0,131072,602112,1538377,1915209,890880,360448,131072,131072,360448,890880,0,0,1538377,890880,602112,602112,890880,1551177,2932956,0,2851145,1940809,1538377,1546057,1988425,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073692774399,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197923839,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206207629393022
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(8,⟨1,1,12288⟩,⟨1,1,5632⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40) → (i=34 → s≠24) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 → chart.extra 44 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠24 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h34
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m171,m171,m171,m171,m171,m171,m171,m171,m171,m6,m171,m2,m171,m117,m171,m171,m171,m171,m171,m129,m171,m171,m171,m4,m171,m171,m171,m171,m171,m5,m171,m171,m171,m171,m165,m7,m171,m171,m171,m89,m171,m87,m171,m171,m172,m171,m171,m10,m171,m171,m171,m171,m171,m171,m171,m9,m171,m171,m171,m12,m171,m171,m171,m171]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[16458,10314,4499,(-1316),(-7131),(-12946),(-18761),(-24576),(-30391),(-36206),(-30227),(-24247),(-18268),(-12288),0]) (.tiny #[0,(-6144),(-12288),(-18432),(-24576),(-34816),(-40960),(-47104),(-53248),(-59392),(-69632),(-75776),(-81920),(-88064),(-94208)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 5632 #[0,(-19712),(-39424),(-59136),(-78848)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-129682),(-123758),(-117833),(-102473),(-94281),(-97792),(-82432),(-74240),(-68316),(-62391),(-54199),(-48274),(-42350),(-26990),(-18798)]) (.tiny #[0,(-16896),(-33792),(-50688),(-67584),(-91136),(-108032),(-124928),(-141824),(-158720),(-182272),(-199168),(-216064),(-232960),(-249856)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,(-146615),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,(-4608)]) (.straight 1 0 #[0,28489,(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualCharta82cc52c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,59,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[6454,4610,2766,922,(-922),(-2766),(-4610),(-6454)]),(-72),(-8298),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-6454),(-4610),(-2766),(-922),922,2766,4610,6454]),(-70),6454,2^60⟩),(⟨EasternCensus.owner30,false,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-40),0,2^60⟩,⟨EasternCensus.owner30,true,(Array.replicate 7 #[3584,2560,1536,512,(-512),(-1536),(-2560),(-3584)]),(-48),512,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[35328,30720,26112,19968,15360,10752,4608,0],#[10240,0,(-6144),(-10752),(-15360),(-21504),(-26112),(-30720)],#[(-120832),(-119808),(-121856),0,0,(-152576),(-162816),(-121344)]],(-6),(-98816),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-14336),(-16384),(-22528),(-32768),(-47104),(-61440),(-63488),(-18432)],#[14336,0,(-14336),(-16384),(-22528),(-32768),(-47104),(-61440)],#[55296,32768,30720,228659,14336,0,(-14336),(-16384)]],(-16),(-43008),2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[950886,968226,985566,952798,970138,974234,967953,972049],#[343927,875383,328499,345839,579516,330411,347750,328226],#[(-12971),(-14199),(-1911),44237,(-1911),0,4096,0]],(-26),1283208,2^60⟩,⟨EasternCensus.owner58,true,#[#[(-6007),(-4096),0,(-4096),(-8192),(-16384),(-20480),(-28672)],#[6007,1911,3823,(-10377),(-18569),(-22665),(-8465),(-16657)],#[18569,22665,24576,28672,24576,12288,0,18569]],(-14),(-4096),2^60⟩),(⟨EasternCensus.owner68,false,#[#[30822,55398,(-81920),(-57344),(-32768),(-24576),0,8192],#[(-131072),(-106496),(-98304),(-73728),(-49152),(-40960),(-16384),(-8192)],#[(-122880),(-98304),(-90112),(-65536),(-40960),(-32768),(-8192),0]],(-28),(-122880),2^60⟩,⟨EasternCensus.owner68,true,#[#[117487,107110,94447,84070,71407,61030,48367,35703],#[46080,35703,23040,12663,0,(-12663),(-23040),(-35703)],#[69120,58743,46080,35703,52361,10377,0,(-12663)]],(-14),148718,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-1208422),(-1208422),(-1208422),(-1208422),(-1208422),(-1208422),(-1208422),(-1208422)],#[1253478,1204326,1204326,1204326,1206374,1204326,1204326,1274368],#[8192,0,0,0,0,0,0,29082]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-1121382),(-1121382),(-1121382),(-1121382),(-1121382),(-1121382),(-1121382),(-1121382)],#[51200,0,0,0,0,0,0,49152],#[1129574,1117286,1117286,1117286,1117286,1117286,1117286,1125478]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-42086),(-24576),0,12288,12288,0,(-24576),(-61440)],#[0,24576,42086,54374,54374,42086,17510,(-19354)]],(-7),13824,2^60⟩,⟨EasternCensus.owner71,true,#[#[0,20173,44749,122982,128102,84480,96768,133632],#[(-361062),(-324198),(-209818),(-262758),(-250470),(-238182),(-235315),(-210739)]],(-21),(-152166),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[10240,0,0,0,0,0,0,0],#[0,0,0,0,0,0,15360,20890]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1151078),(-1151078),(-1151078),(-1151078),(-1151078),(-1151078),(-1151078),(-1152102)],#[1180774,1152102,1152102,1166438,1166438,1152102,1152102,1176678],#[3072,3755,0,0,(-1024),(-1024),(-1024),(-1024)]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-82534),(-71373),(-24576),0,0,(-22733),(-73728),(-52838)],#[(-82534),51302,(-11162),0,0,(-24576),(-73728),(-1741)]],(-7),(-79463),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-69632),20139,(-17818),0,0,0,(-24576),(-73728)],#[(-45056),(-45056),(-10138),133837,72909,24576,0,12800]],(-9),(-41984),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[(-16930),(-6690),0,(-10240),(-2867),7373,2935,13175],#[538112,548352,543915,554155,563371,551287,557978,568218]],(-14),551287,2^60⟩,⟨EasternCensus.owner75,true,#[#[978842,989082,979593,989833,979593,989833,979593,982118],#[(-2526),0,(-10240),19661,(-10240),0,(-9489),751]],(-14),979592,2^60⟩),(⟨EasternCensus.owner76,false,#[#[49152,71680,49152,55296,55296,49152,77824,49152],#[0,(-71680),(-49152),(-55296),(-55296),(-49152),(-71680),20890]],(-14),0,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-6144),16384,(-6144),0,0,(-6144),22528,(-6144)],#[0,(-22528),0,(-6144),(-6144),0,(-22528),49152]],(-14),(-6144),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[81237,60757,49220,46148,53521,49220,68676,102127],#[(-89156),(-68676),(-49220),(-53521),0,(-49220),(-60757),(-81237)]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[30515,15360,(-5120),(-17681),2799,0,20480,40960],#[418133,438613,459093,456294,512341,464213,443733,428578]],(-14),459093,2^60⟩),(⟨EasternCensus.owner78,false,#[#[958566,946278,986419,946278,953651,965939,978227,979456],#[(-13517),(-12288),0,12288,19661,7373,19661,20275]],(-14),965939,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-3277),(-17613),(-12288),(-24576),(-12288),0,(-12288),0],#[(-31130),(-18842),(-31130),(-18842),0,(-18842),(-13517),(-25805)]],(-14),(-31130),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[1229,(-36864),(-18432),0,7373,9216,3891,22323],#[0,18432,13107,14950,22323,40755,59187,40755]],(-14),22323,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-3277),15155,(-3277),(-205),(-1434),0,18432,0],#[78643,(-18432),0,1434,202445,3277,(-15155),3277]],(-14),0,2^60⟩),(⟨EasternCensus.owner81,false,#[#[192512,(-2048),(-16384),(-34816),(-34816),(-16384),(-2048),0],#[(-16384),(-14336),0,18432,18432,0,(-14336),(-43008)]],(-14),(-16384),2^60⟩,⟨EasternCensus.owner81,true,#[#[1402982,1400934,1386598,1368166,1368166,1386598,1400934,1595494],#[2048,0,14336,32768,32768,14336,0,(-2048)]],(-14),1400934,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[169984,0,(-30720),(-57344),(-57344),(-26624),0,190874],#[(-20890),5734,32358,63078,63078,36454,5734,0]],(-14),5734,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-26624),(-45056),(-83968),(-83968),(-53248),(-26624),(-4096)],#[0,22528,49152,79872,79872,53248,22528,(-4096)]],(-14),(-4096),2^60⟩),(⟨EasternCensus.owner83,false,#[#[112230,123290,106906,90522,64205,16384,0,(-16384)],#[128614,112230,95846,79462,31642,5325,(-11059),0]],(-14),112230,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-20070),0,16384,32768,52599,68983,66697,77995],#[113254,124553,122266,228591,158481,174865,194935,211319]],(-14),191249,2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,255388,157184,489984,183296,532687,393216,1562727,164864,3118080,155648,2227200,835071,1021885,(-2174156),1330176,(-972390),1562729,901120,1562727,194560,4887552,495172,1562726,821250,1413740,1562726,6974464,139264,1409234,462848,1562726,2124800,6773760,32768,1562726,445440,4849664,32768,5152768,32768,1562730,4319232,251904,32768,7275520,183296,1562727,1562726,1019907,32768,1562731,539136,4963328,513024,428032,32768,8881152,32768,521830,1562731,1562731],#[0,2818351,1908736,1534976,1533952,1926554,2863407,0,0,0,894976,602112,602112,894976,1534977,0,1914880,894976,360448,131072,131072,360448,894976,1972736,1538048,602112,131072,0,0,131072,602112,1533952,1538048,602112,131072,0,0,131072,602112,1541325,1916723,894976,360448,131072,131072,360448,894976,0,0,1554091,894976,602112,602112,894976,1556273,2939080,0,0,1959214,0,1554842,1993928,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584319,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 3818630271545080958
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1844)⟩,⟨1,1,1844⟩),(5,⟨1,1,0⟩,⟨1,1,(-1024)⟩),(8,⟨1,1,12288⟩,⟨1,1,4096⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=9 → s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m173,m173,m173,m173,m173,m173,m173,m173,m173,m174,m173,m2,m173,m117,m173,m173,m173,m173,m173,m175,m173,m173,m173,m4,m173,m173,m173,m173,m173,m5,m173,m173,m173,m173,m176,m7,m173,m173,m173,m89,m173,m87,m173,m173,m46,m173,m173,m10,m173,m173,m173,m173,m173,m173,m173,m9,m173,m173,m173,m12,m173,m173,m173,m173]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1844) #[0,6454,12908,19362,25816,32270,38724,45178,51632,58086]) (.straight 1 1844 #[0,(-6454),(-12908),(-19362),(-25816),(-32270),(-38724),(-45178),(-51632),(-58086)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0]) (.straight 1 (-1024) #[0,3584,7168,10752,14336,17920,21504,25088]) rfl rfl rfl EasternCensus.covers30,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[45568,35328,29184,24576,19968,13824,9216,4608,(-1536),(-6144),(-10752),(-16896),(-21504),(-26112),(-30720)]) (.tiny #[0,(-14336),(-28672),(-30720),(-36864),(-47104),(-61440),(-75776),(-77824),(-83968),(-94208),(-108544),(-122880),(-124928),(-79872)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[1294813,1312153,1279385,1296725,1314065,1281297,1298636,1279112,1283209,1300548,1281024,1298364,1302460,1296179,1300275]) (.tiny #[0,(-4096),(-2185),(-16384),(-24576),(-28672),(-26761),(-22665),(-26761),(-34953),(-39049),(-47241),(-51337),(-37137),(-45329)]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-100250),(-75674),(-212992),(-188416),(-180224),(-155648),(-131072),(-122880),(-98304),(-90112),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[163567,153190,140527,130150,117487,104824,94447,81783,71406,58743,48366,35703,23040,12663,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-1208422),(-4096),(-4096)]) (.straight 1 0 #[0,(-1121382),(-1121382),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) (.tiny #[29696,1024,1024,1024,1024,1024,1024,1024,0,0,1024,1024,0,0,24576]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2d2099ef5b
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,59,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-812),(-580),(-348),(-116),116,348,580,812]),(-83),(-1344),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[42,30,18,6,(-6),(-18),(-30),(-42)]),(-93),536,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-70),0,2^60⟩)),((⟨EasternCensus.owner29,false,(Array.replicate 8 #[(-2604),(-1860),(-1116),(-372),372,1116,1860,2604]),(-54),(-744),2^60⟩,⟨EasternCensus.owner29,true,(Array.replicate 8 #[238,170,102,34,(-34),(-102),(-170),(-238)]),(-50),204,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-23930),(-22583),(-24631),(-30775),(-30775),(-35572),(-43063),(-41716)],#[23930,19133,11642,12989,10941,12288,4797,0],#[(-1347),0,2048,0,(-6144),(-16384),(-30720),(-9890)]],(-6),(-12288),2^60⟩,⟨EasternCensus.owner34,true,#[#[(-29134),(-31182),(-34153),(-41883),(-44855),(-52585),(-60315),(-63287)],#[29134,26162,18432,16384,40556,0,(-2971),(-10702)],#[43470,29134,28672,162161,145021,10240,0,(-2048)]],(-16),(-10702),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-37373),(-26695),(-16017),(-5339),5339,16017,26695,37373]),(-40),57486,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-7399),(-5285),(-3171),(-1057),1057,3171,5285,7399]),(-35),(-6920),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-896),(-640),(-384),(-128),128,384,640,896]),(-49),2304,2^60⟩)),((⟨EasternCensus.owner58,false,#[#[199073,203169,201555,199940,204036,208132,210466,226588],#[(-2481),1615,0,(-1615),2481,(-183556),(-185171),(-186785)],#[(-23681),(-21347),(-17251),(-13155),(-13155),(-16384),(-12288),0]],(-26),0,2^60⟩,⟨EasternCensus.owner58,true,#[#[3338,0,4096,0,(-3931),(-7269),(-3173),923],#[108491,0,4096,494784,(-3173),(-7269),(-3173),923],#[(-758),3338,0,4096,0,(-3931),(-7269),(-11365)]],(-14),(-3931),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-3234),(-2310),(-1386),(-462),462,1386,2310,3234]),(-35),2098,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-3234),(-2310),(-1386),(-462),462,1386,2310,3234]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[(-495289),(-503481),(-528057),(-503481),(-495289),(-487097),(-482115),(-473347)],#[(-45942),(-37750),(-32768),(-24576),0,297794,22375,(-24576)]],(-14),(-519865),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-24576),0,8192,0,4153,12345,13045,15660],#[(-2615),0,700,88525,74081,4853,29429,37621]],(-14),13045,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[(-8192),0,24576,32768,57344,65536,90112,98304],#[(-926533),(-901957),(-893765),(-869189),(-858753),(-836421),(-811845),(-803653)],#[(-57344),(-32768),(-10435),0,24576,32768,57344,65536]],(-28),(-762693),2^60⟩,⟨EasternCensus.owner68,true,#[#[65536,57344,49152,40960,32768,8192,0,(-8192)],#[(-65536),(-73728),(-81920),(-90112),(-98304),(-122880),(-131072),(-139264)],#[8192,0,(-8192),44036,(-40960),(-49152),(-57344),(-65536)]],(-14),(-65536),2^60⟩),(⟨EasternCensus.owner70,false,#[#[392,392,2770,4610,5001,5001,6628,8468],#[43008,(-5001),(-3858),0,(-392),(-392),0,71781],#[6345,(-1839),0,2770,2770,2770,3858,33493]],(-21),6866,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,10057,0],#[49698,0,0,0,0,0,0,0],#[9518,0,0,38,0,0,0,9454]],(-21),4096,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-961936),(-937360),(-912784),(-899621),(-891288),(-912784),(-937360),(-918536)],#[12288,36864,61440,138840,132837,61440,36864,0]],(-7),(-886672),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-128651),(-79499),(-42635),25812,(-5771),(-5771),(-5771),0],#[0,3250,27826,40114,45885,45885,45885,112759]],(-21),41650,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-5943),(-5257),(-3162),(-1371),(-686),0,0,2781],#[18760,(-4571),(-2781),0,686,686,1371,47533],#[(-5257),(-4571),(-1790),0,0,686,8667,3467]],(-21),36,2^60⟩,⟨EasternCensus.owner72,true,#[#[173742,173742,173704,173056,173056,174389,173742,173640],#[64,(-584),38,38,102,0,(-648),25399],#[648,648,648,0,(-38),584,584,584]],(-21),177664,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-45857),(-21281),0,24576,24576,0,(-49152),(-122880)],#[(-24576),0,21281,76751,83037,21281,(-27871),(-101599)]],(-7),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-49152),(-24576),0,0,0,0,(-7930),(-49216)],#[(-49152),(-49152),(-49152),(-24576),95869,0,(-24576),(-6688)]],(-9),(-46080),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-31371),(-41611),(-697),(-44521),(-36814),0,(-19301),(-9061)],#[(-17512),(-7272),0,10240,17948,7708,15037,4797]],(-14),(-26574),2^60⟩,⟨EasternCensus.owner75,true,#[#[8621,(-1619),(-2751),0,(-51),10189,10674,16867],#[0,6193,6678,26138,26087,19618,18486,8246]],(-14),16867,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[0,22528,0,3191,3191,0,26441,0],#[43913,(-23671),0,(-4334),(-4334),(-1143),(-23671),72686]],(-14),(-1143),2^60⟩,⟨EasternCensus.owner76,true,#[#[(-53486),(-27045),(-53486),(-50295),(-50295),(-53486),(-30958),(-53486)],#[105232,30958,53486,50295,50295,53486,30958,105079]],(-14),0,2^60⟩),(⟨EasternCensus.owner77,false,#[#[53884,13477,(-1236),(-21716),(-13828),0,20480,77451],#[(-27483),(-7003),13477,27306,35193,14713,0,(-20480)]],(-14),13477,2^60⟩,⟨EasternCensus.owner77,true,#[#[51843,(-10131),0,(-19563),(-19546),934,20123,60564],#[(-40603),(-20123),(-934),34978,31974,0,10131,(-10349)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[(-260909),(-269430),(-257142),(-269430),(-261722),(-214618),(-250459),(-238600)],#[(-30830),(-18971),(-19996),(-7708),0,(-12288),0,12932]],(-14),(-269430),2^60⟩,⟨EasternCensus.owner78,true,#[#[3991,0,12288,0,(-51),12237,(-51),12237],#[(-12288),0,(-12288),0,4101,(-12339),(-51),(-1994)]],(-14),(-51),2^60⟩),(⟨EasternCensus.owner79,false,#[#[(-473298),(-491730),(-510162),(-491730),(-471119),(-458206),(-476638),(-431684)],#[0,18432,0,15092,33524,51956,33524,15092]],(-14),(-458206),2^60⟩,⟨EasternCensus.owner79,true,#[#[8729,18432,0,(-55296),(-44221),11075,29507,15271],#[14236,0,55296,73728,84803,66371,11075,20778]],(-14),29507,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[0,22629,(-3182),(-19958),(-19958),284,22629,241867],#[0,6144,28489,48731,48731,31956,6144,28773]],(-14),28773,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,(-197154),(-211069),(-239741),(-239741),(-211069),(-197154),(-197700)],#[(-101433),(-101979),(-80739),(-59392),(-59392),(-88064),(-101979),(-101586)]],(-14),(-299133),2^60⟩),(⟨EasternCensus.owner82,false,#[#[372190,206302,187870,157150,157150,185584,206302,237022],#[0,30720,51438,79872,79872,49152,30720,28773]],(-14),237022,2^60⟩,⟨EasternCensus.owner82,true,#[#[152,(-24030),(-43605),(-73182),(-73182),(-42462),(-24030),0],#[(-183774),(-159744),(-141312),(-110592),(-110592),(-140169),(-159744),(-183926)]],(-14),(-183774),2^60⟩)),(⟨EasternCensus.owner83,false,#[#[16384,0,(-35251),(-39315),(-49750),(-98255),(-114639),(-131023)],#[95772,79388,63004,73081,48505,0,(-16384),(-51635)]],(-14),(-35251),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-39129),(-41612),(-25228),(-16384),0,16384,32768,63293],#[(-65536),(-49152),(-32768),(-16384),0,8844,25228,22745]],(-14),(-16384),2^60⟩))
def bank7:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140642,257207,156866,428104,185527,523855,397919,819229,166250,3118080,157034,2227200,358581,1072721,160649,358587,358583,1095053,949836,562520,95113,4887552,449678,358581,358581,1358343,(-18273),6974464,358583,358585,465124,358583,2124800,6773760,32768,411238,447716,4849664,32768,5152768,32768,1019284,1422407,358583,32768,7275520,185527,1120065,449102,1016698,32768,2002139,540122,4963328,514260,358583,32768,8881152,32768,358583,1581982,1373350],#[0,2844141,1913721,1527677,1527627,1926661,2869937,0,0,0,889830,599881,599881,889792,1529143,0,1922306,890997,358217,131072,131072,358217,890936,1963771,1534315,599881,131072,0,0,131072,599881,1534166,1534550,599881,131072,0,0,131072,599881,1542798,1926642,894464,360448,131072,131072,360448,894404,0,0,1543670,895772,599881,599881,896504,1555963,2987513,0,2854824,1949612,0,1556402,1962547,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank7,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584319,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302627786122067967,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 3962745459620936830
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,232⟩,⟨1,1,(-12)⟩),(4,⟨1,1,(-2048)⟩,⟨1,1,0⟩),(5,⟨1,1,744⟩,⟨1,1,(-68)⟩),(8,⟨1,1,10678⟩,⟨1,1,4096⟩),(9,⟨1,1,2114⟩,⟨1,1,256⟩),(11,⟨1,1,924⟩,⟨1,1,0⟩),(13,⟨1,1,924⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40 ∧ s≠57) → (i=9 → s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 ∧ s≠57 → chart.extra 44 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m177,m177,m177,m177,m177,m177,m177,m177,m177,m178,m177,m2,m177,m117,m177,m177,m177,m177,m177,m179,m177,m177,m177,m4,m177,m177,m177,m177,m177,m5,m177,m177,m177,m177,m176,m7,m177,m177,m177,m89,m177,m87,m177,m177,m180,m177,m177,m10,m177,m177,m177,m177,m177,m177,m177,m9,m177,m177,m177,m12,m177,m177,m177,m177]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 232 #[0,(-812),(-1624),(-2436),(-3248),(-4060),(-4872),(-5684),(-6496),(-7308),(-8120),(-8932),(-9744),(-10556),(-11368)]) (.straight 1 (-12) #[0,42,84,126,168,210,252,294,336,378,420,462,504,546,588]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 744 #[0,(-2604),(-5208),(-7812),(-10416),(-13020),(-15624),(-18228),(-20832)]) (.straight 1 (-68) #[0,238,476,714,952,1190,1428,1666,1904]) rfl rfl rfl EasternCensus.covers29,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[0,(-4797),(-12288),(-10941),(-12989),(-19133),(-19133),(-23930),(-31421),(-30074),(-32122),(-30775),(-38266),(-43063),(-41716)]) (.tiny #[0,(-2972),(-10702),(-12750),(-15721),(-29134),(-32105),(-39836),(-41884),(-44855),(-52585),(-60315),(-63287),(-71017),(-73989)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 10678 #[0,(-37373),(-74746),(-112119),(-149492)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 2114 #[0,(-7399),(-14798),(-22197),(-29596),(-36995),(-44394)]) (.straight 1 256 #[0,(-896),(-1792),(-2688),(-3584),(-4480),(-5376)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[196592,200688,199073,197458,201554,15517,13902,12288,16384,14769,13155,17251,21347,23681,39803]) (.tiny #[111829,3338,0,4096,0,(-3931),(-7269),(-3173),(-7269),(-11200),(-14538),(-10442),(-6346),(-2250),1846]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 924 #[0,(-3234),(-6468),(-9702),(-12936),(-16170)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 924 #[0,(-3234),(-6468),(-9702),(-12936)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[(-934725),(-926533),(-901957),(-893765),(-869189),(-860997),(-836421),(-828229),(-803653),(-795461),(-770885),(-760449),(-738117),(-713541),(-705349)]) (.tiny #[0,(-8192),(-16384),(-24576),(-32768),(-57344),(-65536),(-73728),(-81920),(-90112),(-114688),(-122880),(-131072),(-139264),(-147456)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[43400,(-4609),(-4609),(-3466),(-1088),0,0,392,2770,4609,4609,5001,6628,8468,80249]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[12817,(-10514),(-9828),(-8038),(-5943),(-5257),(-4572),(-4571),(-2781),0,685,686,1371,4152,50314]) (.tiny #[173806,173158,173158,173120,172472,172472,173094,173094,173056,172408,172408,173741,173094,172992,199039]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart2d2099ef5b
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc67e63b275
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[3346,2390,1434,478,(-478),(-1434),(-2390),(-3346)]),(-72),(-4302),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-15295),(-10925),(-6555),(-2185),2185,6555,10925,15295]),(-70),12973,2^60⟩),(⟨EasternCensus.owner34,false,#[#[61440,51200,49152,43008,40960,34816,30720,26624],#[2048,0,(-6144),(-8192),(-14336),(-18432),(-22528),(-26624)],#[10240,8192,2048,0,(-6144),(-16384),(-26624),(-40960)]],(-6),55296,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-79121),(-82125),(-85129),(-94071),(-107486),(-120900),(-129843),(-138786)],#[67311,56661,53658,44715,35772,26829,13414,0],#[131072,32768,30720,24576,14336,0,(-12151),(-10103)]],(-16),(-47309),2^60⟩)),((⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-37),7680,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-24374),(-17410),(-10446),(-3482),3482,10446,17410,24374]),(-28),(-2868),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner56,false,#[#[(-143360),(-98304),(-61440),235657,318669,0,4096,0],#[0,(-29901),6963,35635,56115,68403,72499,68403]],(-26),72499,2^60⟩,⟨EasternCensus.owner56,true,#[#[101308,0,272794,(-65536),(-58573),(-65536),(-77824),(-98304)],#[126976,131072,126976,114688,94208,65536,28672,0]],(-8),65536,2^60⟩),(⟨EasternCensus.owner68,false,#[#[53828,76646,161963,179302,179302,138667,161485,169677],#[(-53828),(-31010),(-22818),0,22818,31010,53828,62020],#[(-22818),0,8192,37444,53828,62020,84838,93030]],(-28),208878,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-31471),(-54750),(-78029),(-101308),(-124587),(-147866),(-171145),(-110797)],#[162953,139674,116395,93116,69837,46558,23279,0],#[46558,23279,0,26010,(-46558),(-69837),(-93116),(-86818)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[54204,0,0,0,0,0,0,54204],#[1911,0,0,9148,20480,0,0,13244]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-5939),(-5939),(-5939),(-5939),(-5939),(-5939),(-5939),(-5939)],#[0,0,0,0,0,0,0,54204],#[5939,1843,1843,1843,13175,1843,1843,5939]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-841933),(-817357),(-805069),(-792781),(-775305),(-805069),(-829645),(-866509)],#[0,12288,36864,181180,49152,86289,12288,(-24576)]],(-7),(-791245),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-150596),(-113732),(-89156),44305,0,(-52292),(-27716),(-3140)],#[(-1546581),(-1509717),(-1485141),(-1460565),(-1252625),(-1423701),(-1423701),(-1399125)]],(-21),(-1474457),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[266547,266547,266547,266547,266547,266547,266547,296175],#[36659,36659,36659,48947,36659,36659,36659,66287],#[(-61713),(-61713),(-61713),(-61713),(-61713),(-61713),(-61713),(-61713)]],(-21),246101,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),1536,(-4608)],#[0,0,0,0,0,0,0,0],#[0,4233,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-12288),6417,0,24576,24576,0,(-49152),(-122880)],#[(-24576),0,0,12288,12288,(-12288),(-61440),(-32290)]],(-7),3072,2^60⟩,⟨EasternCensus.owner74,true,#[#[(-497937),(-497937),(-497937),(-473361),(-473361),(-497937),(-512137),(-584909)],#[(-1121553),(-1159373),(-1134797),(-1134797),(-1134797),(-1134797),(-1159373),(-1135889)]],(-9),(-1629662),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[0,(-15428),(-25668),(-13380),1092,11332,1092,11332],#[(-10240),0,(-10240),4233,16521,26761,16521,7782]],(-14),1092,2^60⟩,⟨EasternCensus.owner75,true,#[#[3140,(-7100),(-11332),(-21572),(-10240),0,(-10240),0],#[(-564975),(-554735),(-564975),(-550366),(-543403),(-553643),(-557875),(-568115)]],(-14),(-564975),2^60⟩),(⟨EasternCensus.owner76,false,#[#[330820,359492,330820,328499,328499,336691,365363,634880],#[56115,84787,123699,115507,115507,123699,90658,163567]],(-14),444006,2^60⟩,⟨EasternCensus.owner76,true,#[#[275388,0,(-22528),(-30993),(-30720),(-22528),0,(-22528)],#[22528,0,33041,30720,30993,33041,0,78780]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[61167,19251,0,(-273),11059,(-1229),(-21709),72499],#[0,20480,0,56115,(-956),(-1229),(-20480),(-40960)]],(-14),(-1229),2^60⟩,⟨EasternCensus.owner77,true,#[#[(-76595),(-56115),(-35635),(-56115),(-20480),0,20480,40960],#[(-894839),(-874359),(-853879),(-818244),(-786432),(-818244),(-797764),(-767863)]],(-14),(-853879),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-11332),956,(-11332),(-23620),(-12288),0,(-12288),0],#[0,12288,0,12288,23620,11332,(-956),18022]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[12288,(-3140),956,(-11332),0,12288,0,12288],#[(-12288),0,(-12288),0,13380,(-956),3140,(-9148)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-407415),(-425847),(-444279),(-431309),(-419977),(-438409),(-419977),(-387345)],#[(-18432),0,18432,0,149504,24303,5871,(-12561)]],(-14),(-419977),2^60⟩,⟨EasternCensus.owner79,true,#[#[36864,55296,36864,18432,0,55296,73728,62396],#[(-62396),(-73728),(-18432),249173,(-18432),(-36864),(-55296),(-36864)]],(-14),0,2^60⟩),(⟨EasternCensus.owner81,false,#[#[271974,271155,242483,219955,219955,248354,277026,272247],#[(-23893),(-28672),0,28399,28399,5871,(-22801),(-23620)]],(-14),248354,2^60⟩,⟨EasternCensus.owner81,true,#[#[29764,28672,0,(-22528),(-22255),6144,34816,230332],#[5052,0,34816,57071,57344,34816,6144,5052]],(-14),34816,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[49015,23620,0,(-30720),(-31676),(-1229),29491,49289],#[(-49289),(-29491),1229,31676,30720,0,(-23620),(-49015)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[50244,23620,0,(-30720),(-30447),0,30720,200704],#[(-50244),(-30720),0,30447,30720,0,(-23620),(-50244)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-877329),(-893713),(-910097),(-926481),(-942865),(-959249),(-975633),(-1021030)],#[(-817681),(-834065),(-879462),(-895846),(-912230),(-928614),(-944998),(-961382)]],(-14),(-1838711),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-152030),(-131072),(-114688),(-65536),(-49152),(-32768),(-16384),0],#[(-121719),(-105335),(-88951),(-72567),0,(-7031),13926,30310]],(-14),(-121720),2^60⟩))
def bank5:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,260303,155648,451379,220160,547093,397312,2150400,164864,3118080,155648,2227200,820909,1025198,145613,451386,451379,1207981,451384,579652,451379,4887552,451379,604160,451382,1494212,451379,6974464,222276,451383,466944,362496,2124800,6773760,32768,451379,449536,4849664,32768,5152768,32768,451381,4319232,451379,32768,7275520,220160,451384,451379,1044004,32768,451386,538692,4963328,451380,444143,32768,8881152,32768,443324,451386,451390],#[0,2801521,1910099,0,1534908,1934541,2861050,0,0,0,890880,595968,596241,890880,1551699,0,1899447,890880,360448,131072,131072,360448,892109,1971125,1534908,595968,131072,0,0,131072,603068,1534910,0,595968,131072,0,0,131072,602112,1546242,1936311,890880,360448,131072,131072,360448,890880,0,0,1539140,890880,601839,602112,890880,1557572,2943397,0,0,1939927,1534908,1546240,1986012,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[7],#[4,8],#[],#[],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[7,21],#[22],#[23],#[],#[25],#[26],#[27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[7],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[7,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091019553537142
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-956)⟩,⟨1,1,4370⟩),(7,⟨1,1,12288⟩,⟨1,1,12288⟩),(8,⟨1,1,12288⟩,⟨1,1,6964⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m181,m181,m181,m181,m181,m181,m181,m181,m181,m16,m181,m2,m181,m117,m181,m181,m181,m181,m181,m182,m181,m181,m181,m4,m181,m181,m181,m181,m181,m5,m181,m181,m181,m181,m6,m7,m181,m181,m181,m89,m181,m87,m181,m181,m46,m181,m181,m10,m181,m181,m181,m181,m181,m181,m181,m9,m181,m181,m181,m12,m181,m181,m181,m181]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-956) #[0,3346,6692,10038,13384,16730,20076,23422,26768,30114]) (.straight 1 4370 #[0,(-15295),(-30590),(-45885),(-61180),(-76475),(-91770),(-107065),(-122360),(-137655)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[63488,53248,51200,45056,43008,36864,32768,28672,24576,20480,16384,12288,8192,4096,0]) (.tiny #[(-11810),(-22460),(-25464),(-34406),(-43349),(-53589),(-65707),(-79121),(-82125),(-85129),(-94072),(-107486),(-120900),(-129843),(-138786)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 6964 #[0,(-24374),(-48748),(-73122),(-97496)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[0,22818,31010,53828,76646,84838,107656,115848,138666,146859,169677,192495,200687,223505,231697]) (.straight 1 (-23279) #[0,(-31471),131482,178040]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) (.straight 1 0 #[0,(-5939),(-5939),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,266547,303206,241493]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
end OriginalBoard8.Tariffs.ActualChartc67e63b275
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6956f9abc6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-259),(-185),(-111),(-37),37,111,185,259]),(-83),(-80),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[1029,735,441,147,(-147),(-441),(-735),(-1029)]),(-93),1100,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-72),1251,2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-70),973,2^60⟩)),((⟨EasternCensus.owner22,false,(Array.replicate 7 #[(-6678),(-4770),(-2862),(-954),954,2862,4770,6678]),(-60),10494,2^60⟩,⟨EasternCensus.owner22,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-50),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-18432),(-24576),(-26624),(-32768),4693,(-39595),(-43008),(-46421)],#[18432,16384,10240,8192,3413,0,(-3413),(-6827)],#[0,(-2048),(-8192),(-10240),(-16384),(-22528),(-32768),(-44679)]],(-6),(-14336),2^60⟩,⟨EasternCensus.owner34,true,#[#[1220894,1214750,1208606,1198366,1188126,1173790,1159454,1190593],#[16384,6144,0,(-6144),(-16384),(-30720),(-45056),(-55296)],#[0,(-14336),(-20480),150740,(-36864),(-47104),(-61440),(-59392)]],(-16),1147166,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-37219),(-26585),(-15951),(-5317),5317,15951,26585,37219]),(-37),6853,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-49),81408,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-41048),(-29320),(-17592),(-5864),5864,17592,29320,41048]),(-40),62736,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-27699),(-19785),(-11871),(-3957),3957,11871,19785,27699]),(-28),(-3818),2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-11991),(-8565),(-5139),(-1713),1713,5139,8565,11991]),(-35),(-12168),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩),(⟨EasternCensus.owner56,false,#[#[(-45056),0,530988,493756,449735,98304,102400,98304],#[406350,451406,488270,516942,537422,549710,553806,549710]],(-26),652110,2^60⟩,⟨EasternCensus.owner56,true,#[#[16384,(-4096),0,4096,0,(-4096),(-16384),(-36864)],#[0,(-4096),0,4096,0,(-12288),(-32768),(-9295)]],(-8),0,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-6678),(-4770),(-2862),(-954),954,2862,4770,6678]),(-35),1606,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-6678),(-4770),(-2862),(-954),954,2862,4770,6678]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[(-647),0,(-31819),(-7243),3201,11393,3201,15590],#[(-8156),(-2252),(-10444),0,65319,323466,24576,1595]],(-14),948,2^60⟩,⟨EasternCensus.owner67,true,#[#[13384,(-8487),(-295),(-8487),0,8192,0,8192],#[(-57639),(-49447),(-57639),0,(-40960),(-49152),(-29540),(-49152)]],(-14),(-49447),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-105705),(-85423),(-65140),(-56948),(-36666),(-28474),(-8192),0],#[(-105705),(-85423),(-77231),(-56948),(-36666),(-28474),(-8192),0],#[(-77231),(-56948),(-48756),(-28474),(-8192),0,20282,28474]],(-28),(-77231),2^60⟩,⟨EasternCensus.owner68,true,#[#[781340,756764,748572,723996,715804,691228,666652,642076],#[139264,114688,106496,81920,57344,32768,24576,0],#[114688,90112,81920,73728,49152,8192,0,(-17353)]],(-14),879644,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-4096),(-2705),(-2189),3533,3533,3533,5296,7066],#[(-7629),(-7629),(-2279),(-1763),0,0,1626,63434],#[342,(-7629),(-3533),0,0,0,372,21442]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[155903,155903,155903,155903,155903,155903,155903,155903],#[7257,(-49940),(-49940),(-49940),(-49940),(-49940),(-49940),0],#[12851,0,0,0,0,0,0,7659]],(-21),110059,2^60⟩),(⟨EasternCensus.owner71,false,#[#[381333,393621,418197,457903,430485,465686,393621,429693],#[(-24576),0,12288,24576,140631,12288,(-12288),(-49152)]],(-7),407445,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-104743),(-67879),(-43303),0,(-6439),(-6439),(-6439),5849],#[(-110592),(-73728),(-49152),(-36864),(-24576),(-24576),(-24576),0]],(-21),(-29479),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-12581),(-10305),(-7629),(-7228),(-4952),(-2676),(-2676),0],#[0,0,2676,5353,7629,7629,9905,12181],#[(-4952),(-2676),0,2676,15028,4952,7228,14985]],(-21),4608,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-1159299),(-1159299),(-1159299),(-1160462),(-1160184),(-1160184),(-1160774),(-1161347)],#[1770,1197,607,885,885,(-278),(-278),0],#[1159850,1159558,1156133,1156133,1154969,1155248,1155248,1154658]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[696289,708518,708518,733094,734812,708518,659366,651439],#[(-35448),(-10872),(-10872),1357,55403,(-23219),0,(-146099)]],(-7),700718,2^60⟩,⟨EasternCensus.owner74,true,#[#[16957,50756,0,0,24003,(-523),(-25099),(-74251)],#[130643,130121,130121,275747,230134,113163,88587,65845]],(-9),133192,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-1210),(-1079),(-278),(-10518),0,10240,9928,15543],#[(-5614),0,(-312),10206,20446,10206,11008,11802]],(-14),9928,2^60⟩,⟨EasternCensus.owner75,true,#[#[1098194,1076212,1082745,1072505,1080697,1090937,1080697,1090937],#[(-10240),0,(-10240),0,8192,(-2048),4485,(-5755)]],(-14),1080697,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-3389),19139,0,(-2470),(-2470),0,22528,309732],#[(-55202),(-32674),0,(-7676),(-7676),888,(-29285),57099]],(-14),(-10146),2^60⟩,⟨EasternCensus.owner76,true,#[#[1528470,1550998,1529861,1527390,1527390,1529861,1554603,1529861],#[0,(-22528),0,2470,2470,4797,(-21137),51988]],(-14),1529860,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[64648,34069,20480,0,(-33133),(-12653),34437,81400],#[(-34437),12653,33133,53613,43652,0,(-13589),(-34069)]],(-14),20480,2^60⟩,⟨EasternCensus.owner77,true,#[#[85124,40960,20480,0,12288,24576,42998,63478],#[(-20480),0,18422,30710,42998,22518,2038,(-18442)]],(-14),42998,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-12288),0,(-12288),(-1770),36874,7176,19464],#[(-8946),3342,0,12288,22806,10518,22806,10518]],(-14),10518,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-2889),(-10099),(-8192),(-20480),(-12288),0,794,3643],#[(-13743),(-10894),(-10099),2467,10381,(-1907),0,(-7210)]],(-14),(-10100),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[823089,804657,823089,841521,850446,868878,850446,868878],#[(-128343),(-109911),(-128343),0,(-100986),(-82554),(-64122),(-82554)]],(-14),740535,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-17859),573,(-17859),(-16955),(-35387),0,18432,10326],#[46186,(-35387),0,18432,0,904,(-17528),904]],(-14),(-16955),2^60⟩),(⟨EasternCensus.owner81,false,#[#[(-16045),(-3389),(-32061),(-54589),(-52313),(-28672),0,28672],#[(-28672),0,28672,52313,54589,36301,3389,16045]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-1206352),(-1206955),(-1235627),(-1258155),(-1257877),(-1225788),(-1205564),(-1213609)],#[1213609,1205564,1236512,1257877,1258155,1235627,1206955,1206352]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[162499,(-3389),(-34109),(-60589),(-58313),(-30720),0,30720],#[(-30720),0,30720,58313,60589,34109,3389,(-8531)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-25179),(-51659),(-82379),(-82101),(-52544),(-23788),(-7257)],#[(-16531),0,28756,58313,58591,27871,1391,(-23788)]],(-14),(-23788),2^60⟩),(⟨EasternCensus.owner83,false,#[#[65536,76252,0,28380,0,(-49152),(-65536),(-81920)],#[305185,315901,272417,256033,206881,223265,206881,157729]],(-14),223265,2^60⟩,⟨EasternCensus.owner83,true,#[#[0,(-16384),0,70849,50265,66649,83033,99417],#[(-32768),(-16384),0,16384,79041,66649,83033,66649]],(-14),66649,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140766,254343,158510,1672796,217679,539198,400754,2150400,167726,3118080,158510,2227200,848259,1672796,315084,1672799,(-977910),1390094,1672796,1672798,1672799,4887552,491046,609333,1672796,1443205,(-1059615),6974464,142785,1429256,466591,309970,2124800,6773760,32768,419485,449183,4849664,32768,5152768,32768,1007264,1392344,304845,32768,7275520,217679,1672804,446323,1033769,32768,1672799,540227,4963328,1672801,1672798,32768,8881152,32768,499858,1672799,1672803],#[0,2851092,1908718,0,1524815,1926211,2869529,0,0,0,886722,596791,597069,885838,1526851,0,1917836,891187,354726,131072,131072,354726,892578,1936776,1538724,596791,131072,0,0,131072,598182,1531472,0,599067,131072,0,0,131072,603766,1543898,1947672,894941,360448,131072,131072,360448,893471,0,0,1542914,896629,600180,600458,895747,1559297,2979032,0,2852126,1956325,1546729,1554921,1968502,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank14,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[],#[11],#[],#[13],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302627786122067967,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206207629393014
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,74⟩,⟨1,1,(-294)⟩),(4,⟨1,1,278⟩,⟨1,1,278⟩),(5,⟨1,1,1908⟩,⟨1,1,0⟩),(7,⟨1,1,10634⟩,⟨1,1,12288⟩),(8,⟨1,1,11728⟩,⟨1,1,7914⟩),(9,⟨1,1,3426⟩,⟨1,1,0⟩),(11,⟨1,1,1908⟩,⟨1,1,0⟩),(13,⟨1,1,1908⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40 ∧ s≠57) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 ∧ s≠57 → chart.extra 44 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m183,m183,m183,m183,m183,m183,m183,m183,m183,m16,m183,m2,m183,m117,m183,m183,m183,m183,m183,m184,m183,m183,m183,m4,m183,m183,m183,m183,m183,m5,m183,m183,m183,m183,m6,m7,m183,m183,m183,m89,m183,m87,m183,m183,m185,m183,m183,m10,m183,m183,m183,m183,m183,m183,m183,m9,m183,m183,m183,m12,m183,m183,m183,m183]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 74 #[0,(-259),(-518),(-777),(-1036),(-1295),(-1554),(-1813),(-2072),(-2331),(-2590),(-2849),(-3108),(-3367),(-3626)]) (.straight 1 (-294) #[0,1029,2058,3087,4116,5145,6174,7203,8232,9261,10290,11319,12348,13377,14406]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 278 #[0,(-973),(-1946),(-2919),(-3892),(-4865),(-5838),(-6811),(-7784),(-8757)]) (.straight 1 278 #[0,(-973),(-1946),(-2919),(-3892),(-4865),(-5838),(-6811),(-7784),(-8757)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 1908 #[0,(-6678),(-13356),(-20034),(-26712),(-33390),(-40068),(-46746)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers22,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[0,(-6144),(-8192),(-14336),(-16384),(-22528),(-24576),(-29355),(-32768),(-36182),(-39595),(-43008),(-46422),(-49835),(-53248)]) (.tiny #[1237278,1227038,1220894,1214750,1204510,1190174,1175838,1165598,1159454,1153310,1143070,1128734,1114398,1104158,1135297]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 10634 #[0,(-37219),(-74438),(-111657),(-148876),(-186095)]) (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 11728 #[0,(-41048),(-82096),(-123144),(-164192)]) (.straight 1 7914 #[0,(-27699),(-55398),(-83097),(-110796)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 3426 #[0,(-11991),(-23982),(-35973),(-47964),(-59955),(-71946)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 1908 #[0,(-6678),(-13356),(-20034),(-26712),(-33390)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 1908 #[0,(-6678),(-13356),(-20034),(-26712)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-211410),(-191128),(-182936),(-162654),(-142371),(-134179),(-113897),(-105705),(-85423),(-77231),(-56948),(-36666),(-28474),(-8192),0]) (.tiny #[920604,896028,871452,863260,838684,814108,789532,781340,756764,748572,723996,699420,674844,666652,642076]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-11725),(-11725),(-10334),(-9818),(-4468),(-4096),(-4096),(-2333),(-563),3533,3533,5159,6922,8692,70500]) (.straight 1 0 #[0,155903,105963,105963]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[(-12581),(-12581),(-10305),(-7629),(-7228),(-4952),(-2676),(-2676),0,2676,4953,4953,7229,9505,12181]) (.tiny #[(-1157529),(-1158102),(-1158692),(-1158692),(-1159265),(-1159855),(-1159577),(-1159577),(-1160740),(-1160740),(-1160462),(-1161052),(-1161625),(-1161625),(-1161347)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart6956f9abc6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb0f0382d6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,24,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[683,1365,(-683),0,0,(-683),(-683),(-683)],#[0,683,(-1365),(-683),(-2048),(-2048),(-1365),(-2048)],#[19115,19797,20480,18432,76459,10240,0,(-14336)]],(-6),19114,2^60⟩,⟨EasternCensus.owner34,true,#[#[563712,557568,551424,543232,553472,528896,537088,530944],#[(-479744),(-485888),(-494080),(-457216),(-508416),(-514560),(-506368),(-530944)],#[90112,28672,22528,16384,6144,0,6144,8192]],(-16),57344,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-23891),(-17065),(-10239),(-3413),3413,10239,17065,23891]),(-28),(-2730),2^60⟩)),((⟨EasternCensus.owner56,false,#[#[(-20480),0,12288,142677,12288,0,(-20480),(-40960)],#[0,20480,32768,36864,32768,20480,0,(-20480)]],(-20),(-4096),2^60⟩,⟨EasternCensus.owner56,true,#[#[32768,79189,301739,(-4096),0,4096,16384,193195],#[(-110421),(-98133),(-94037),(-89941),(-85845),(-89941),(-102229),(-122709)]],(-14),(-89941),2^60⟩),(⟨EasternCensus.owner68,false,#[#[48299,56832,65024,94037,81749,90283,98475,106667],#[(-165035),(-156501),(-148309),(-139776),(-131584),(-123392),(-114859),(-106667)],#[0,8533,16725,25600,50176,58368,50176,58368]],(-28),(-1),2^60⟩,⟨EasternCensus.owner68,true,#[#[49152,24576,0,(-24576),(-49152),(-73728),0,7168],#[73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[140629,159744,91477,96939,42325,17749,0,(-31403)]],(-14),75093,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[257365,0,0,0,0,0,0,273749],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,16384]],(-21),4096,2^60⟩,⟨EasternCensus.owner70,true,#[#[885589,885589,885589,885589,885589,885589,885589,885589],#[678741,678741,678741,678741,678741,678741,678741,733355],#[690005,591701,591701,605355,605355,591701,591701,605355]],(-21),2160127,2^60⟩),(⟨EasternCensus.owner71,false,#[#[255659,312320,317099,329387,329387,317099,292523,255659],#[(-61440),(-24576),0,70315,12288,0,(-24576),(-48469)]],(-7),269483,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-82603),(-49152),(-24576),(-12288),0,0,0,(-11605)],#[(-62123),(-25259),(-683),178859,189099,0,0,12288]],(-21),1536,2^60⟩)),((⟨EasternCensus.owner72,false,#[#[857941,857941,857941,857941,857941,857941,857941,857941],#[(-16384),(-46421),(-46421),(-27989),(-27989),(-46421),(-46421),0],#[528555,538112,528555,528555,528555,528555,538112,544939]],(-21),1344683,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,11605],#[0,8192,0,0,0,1365,10923,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-49152),(-4096),0,24576,24576,0,(-49152),(-32768)],#[(-49152),81920,0,24576,24576,0,0,(-32768)]],(-7),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[80043,67755,92331,116907,116907,116907,92331,43179],#[0,0,24576,122880,122880,36864,12288,(-36864)]],(-9),119979,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-10240),0,10240,0,0,10240,0,6144],#[(-6144),0,(-10240),0,0,(-10240),0,10240]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[468139,461995,472235,461995,461995,472235,461995,451755],#[22528,10240,0,10240,10240,0,10240,4096]],(-14),472235,2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-22528),0,(-22528),(-20480),(-20480),(-22528),6144,(-22528)],#[2048,(-20480),2048,0,0,2048,(-20480),2048]],(-14),(-20480),2^60⟩,⟨EasternCensus.owner76,true,#[#[1409195,938837,916309,918357,918357,916309,938837,1214635],#[197973,0,22528,20480,20480,22528,0,0]],(-14),938837,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[651435,629589,609109,610475,610475,609109,629589,667819],#[0,20480,40960,39595,39595,40960,20480,36864]],(-14),650069,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-1365),0,(-20480),(-40960),(-20480),(-20480),0,20480],#[(-61440),(-40960),(-20480),(-20480),0,(-20480),(-4096),(-39595)]],(-14),(-40960),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-4096),8192,12288,0,0,12288,0,12288],#[4267,16555,4267,16555,16555,4267,8363,20651]],(-14),16555,2^60⟩,⟨EasternCensus.owner78,true,#[#[442539,443904,442539,430251,430251,442539,430251,426155],#[16384,12288,0,12288,12288,0,20480,0]],(-14),442539,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[18432,0,18432,0,0,18432,36864,55296],#[(-36864),(-18432),0,18432,18432,0,18432,0]],(-14),18432,2^60⟩,⟨EasternCensus.owner79,true,#[#[194048,202240,200875,182443,182443,200875,211797,221355],#[(-9557),0,10923,29355,29355,10923,9557,17749]],(-14),211797,2^60⟩),(⟨EasternCensus.owner81,false,#[#[211627,15701,(-12971),(-41643),(-41643),(-12971),15701,16384],#[(-16384),(-15701),19115,41643,41643,12971,(-15701),0]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[886955,886272,857600,828928,828928,857600,886272,857600],#[714240,589995,624811,647339,647339,624811,589995,589312]],(-14),1476267,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[70315,61440,30720,0,0,30720,61440,249173],#[(-86699),(-61440),(-30720),0,0,(-30720),(-61440),(-70315)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-304640),(-605013),(-635733),(-666453),(-666453),(-635733),(-605013),(-635733)],#[704683,605013,635733,666453,666453,635733,605013,579755]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[(-24235),0,(-78848),(-74411),(-90795),(-107179),(-123563),(-107179)],#[28331,79872,28331,11947,(-4437),0,(-16384),(-54613)]],(-14),(-78848),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-173397),(-195584),(-179200),(-142336),(-93184),(-76800),(-26283),0],#[(-529237),(-480085),(-463701),(-414549),(-366763),(-361301),(-344917),(-335019)]],(-14),(-540501),2^60⟩)))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,1041237,183296,542719,397312,2150400,164864,3118080,155648,2227200,816810,1041238,1041237,1041242,1041237,1221292,1041237,1041237,1041237,4887552,1041237,1041237,1041238,1356801,1041237,6974464,(-381781),1041238,466944,1041237,2124800,6773760,32768,368299,449536,4849664,32768,5152768,32768,1003178,4319232,329728,32768,7275520,183296,1041237,1041237,1041237,32768,1861294,538282,4963328,1041238,1041238,32768,8881152,32768,1041237,1584814,1041238],#[0,2874706,1932630,1535318,1535318,1936726,2886994,0,0,0,890880,602112,602112,890880,1555798,0,1949014,890880,360448,131072,131072,360448,890880,1968807,0,602112,131072,0,0,131072,602112,1535318,0,602112,131072,0,0,131072,602112,1535318,1949015,890880,360448,131072,131072,360448,890880,0,0,1553068,890880,602112,602112,890880,1562623,2994175,0,0,1949014,1551702,1551702,1998164,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank7,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank9,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank11,bank12,bank13,bank14,bank15,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),bank20,(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank24,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank28,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank30,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2)],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[],#[15],#[8,16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091019536759934
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,12288⟩,⟨1,1,6826⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m186,m186,m186,m186,m186,m186,m186,m186,m186,m62,m186,m2,m186,m117,m186,m186,m186,m186,m186,m187,m186,m186,m186,m4,m186,m186,m186,m186,m186,m5,m186,m186,m186,m186,m6,m7,m186,m186,m186,m89,m186,m87,m186,m186,m46,m186,m186,m10,m186,m186,m186,m186,m186,m186,m186,m9,m186,m186,m186,m12,m186,m186,m186,m186]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.1.1 axisTuples0.1.1.2 (.tiny #[683,1365,(-683),0,(-2048),(-1366),(-2731),(-2731),(-2048),(-2731),(-2731),(-2731),(-2731),(-2731),(-2731)]) (.tiny #[83968,77824,69632,63488,55296,49152,43008,32768,26624,20480,12288,22528,(-2048),6144,0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 6826 #[0,(-23891),(-47782),(-71673),(-95564)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[(-116736),(-108203),(-100011),(-91477),(-83286),(-75093),(-66560),(-58368),(-49835),(-41643),(-33110),(-24918),(-16725),(-8192),0]) (.straight 1 (-24576) #[0,49152,122880,263509]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,885589,1564330,2156031]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,857941,811520,1340075]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137595+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartbb0f0382d6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart25737fa039
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-10682),(-7630),(-4578),(-1526),1526,4578,7630,10682]),(-70),9678,2^60⟩),(⟨EasternCensus.owner30,false,(Array.replicate 7 #[(-1169),(-835),(-501),(-167),167,501,835,1169]),(-46),(-501),2^60⟩,⟨EasternCensus.owner30,true,(Array.replicate 7 #[0,0,0,0,0,0,0,0]),(-54),0,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[17093,11619,6144,0,9132,2988,12120,5976],#[(-815900),(-822044),(-828188),(-833663),(-839137),(-845281),(-836149),(-842293)],#[53957,48483,43008,100619,30720,24576,14336,0]],(-6),(-766039),2^60⟩,⟨EasternCensus.owner34,true,#[#[2717,0,(-6144),(-16384),(-11933),(-31124),0,2717],#[35485,29341,26624,63114,10240,0,(-4500),(-23692)],#[42609,0,(-2048),(-8192),(-18432),(-32553),(-42793),(-40745)]],(-16),(-21644),2^60⟩),(⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-4270),(-3050),(-1830),(-610),610,1830,3050,4270]),(-37),2146,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-20664),(-14760),(-8856),(-2952),2952,8856,14760,20664]),(-49),39912,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-39130),(-27950),(-16770),(-5590),5590,16770,27950,39130]),(-40),59996,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-18060),(-12900),(-7740),(-2580),2580,7740,12900,18060]),(-28),(-1064),2^60⟩),(⟨EasternCensus.owner51,false,(Array.replicate 5 #[(-1169),(-835),(-501),(-167),167,501,835,1169]),(-21),(-969),2^60⟩,⟨EasternCensus.owner51,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-47),1536,2^60⟩)),((⟨EasternCensus.owner58,false,#[#[(-4096),0,(-4096),4491,2988,(-1108),(-13396),(-17492)],#[9300,5204,9300,(-4096),0,(-4096),0,(-26079)],#[(-685996),(-690092),(-702380),(-663691),(-663691),(-699392),(-695296),(-699392)]],(-26),(-725471),2^60⟩,⟨EasternCensus.owner58,true,#[#[0,(-4096),(-7938),(-12034),(-24322),(-28164),(-32260),(-36356)],#[12288,0,(-3842),(-7938),(-12034),(-24322),(-28164),(-32260)],#[(-23391),(-3283),(-31329),0,(-47713),(-51555),(-55651),(-59747)]],(-14),(-55651),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1169),(-835),(-501),(-167),167,501,835,1169]),(-35),2393,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1169),(-835),(-501),(-167),167,501,835,1169]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-8192),16384,24576,49152,57344,65536,90112,98304],#[(-98304),(-73728),(-65536),(-40960),(-32768),(-24576),0,8192],#[(-106496),(-81920),(-73728),(-49152),(-32768),(-32768),(-8192),0]],(-28),0,2^60⟩,⟨EasternCensus.owner68,true,#[#[58047,45449,20873,0,0,(-40878),20772,(-3804)],#[0,(-20873),(-45449),(-17170),(-82623),(-107199),(-119798),(-144374)],#[82623,61751,37175,24576,0,(-24576),(-37175),(-61751)]],(-14),(-16385),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-5435),(-5435),(-5100),(-4096),(-4096),(-4096),(-3761),(-3427)],#[52579,0,669,1004,1339,1339,1673,58264],#[10280,(-1339),(-669),12288,12288,0,335,15965]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[53583,0,0,0,0,0,0,53583],#[(-34206),(-34206),(-34206),(-34206),(-34206),(-34206),(-34206),(-34206)]],(-21),(-30110),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-31844),0,24576,36864,51136,24576,0,(-2109)],#[(-56420),(-24576),0,12288,12288,0,(-24576),(-51242)]],(-7),(-18020),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-143341),(-106477),(-81901),(-57325),0,(-45037),(-57325),(-20461)],#[(-98304),(-61440),(-24576),118717,151840,12288,0,24576]],(-21),(-43501),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[38858,38858,39695,39527,39527,40699,40699,40197],#[(-5686),(-33688),(-33856),(-30030),(-20898),(-33186),(-32015),0],#[(-12121),0,(-10949),(-10949),(-10280),(-10280),(-10280),(-6435)]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[186362,186362,187199,187199,187199,187199,187199,187199],#[0,(-25516),(-26353),(-26353),(-26353),(-26353),(-25516),0],#[(-87769),(-88606),(-88606),(-88606),(-87769),(-87769),(-87769),(-87769)]],(-21),76848,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-18264),0,16070,40646,48559,16070,(-33082),(-8354)],#[(-39642),(-15066),1004,19268,19268,0,95117,(-15512)]],(-7),4076,2^60⟩,⟨EasternCensus.owner74,true,#[#[0,0,5510,30086,32394,32394,27821,(-41334)],#[(-7818),(-5510),19066,24576,24576,31558,0,(-30194)]],(-9),27648,2^60⟩)),((⟨EasternCensus.owner75,false,#[#[(-10551),(-311),(-10551),(-20791),(-11994),(-1754),(-10240),0],#[(-10240),0,(-8486),1754,12599,311,(-9929),11201]],(-14),(-10240),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,(-10240),15715,(-18453),(-10240),0,(-10240),0],#[(-8213),2027,(-8213),5079,10240,0,2027,(-8213)]],(-14),(-8213),2^60⟩),(⟨EasternCensus.owner76,false,#[#[(-22528),0,(-22528),(-29126),(-29126),(-20934),1594,(-20934)],#[(-5686),(-81501),(-43259),(-50781),(-50781),(-57380),(-79908),0]],(-14),(-79908),2^60⟩,⟨EasternCensus.owner76,true,#[#[301096,22528,0,(-11658),(-8192),0,32138,301096],#[0,(-37573),(-15045),(-6853),(-3387),0,(-37573),40251]],(-14),(-15045),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[7295,(-43297),(-26225),(-46705),(-37908),(-26560),(-6080),14400],#[(-37217),(-16737),3743,15091,23888,3408,20480,0]],(-14),(-22817),2^60⟩,⟨EasternCensus.owner77,true,#[#[50554,9259,(-48816),(-20480),0,(-11221),9259,50554],#[(-40960),(-20480),0,(-11221),44705,37595,17115,(-4604)]],(-14),(-11221),2^60⟩),(⟨EasternCensus.owner78,false,#[#[(-7105),3491,(-8797),(-21085),(-12288),0,(-12288),0],#[(-8797),3491,(-8797),3491,14336,0,(-12288),8881]],(-14),(-8797),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-7623),0,(-12034),(-24322),(-16109),(-3821),(-9316),(-5575)],#[(-6459),(-2717),(-8213),12937,12288,0,(-12034),(-4411)]],(-14),(-12034),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-2929),15503,33935,18432,0,18432,30760,55590],#[(-18432),0,12328,30760,12328,(-3175),15257,33689]],(-14),30760,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-16387),2045,(-16387),(-34819),(-53251),0,18432,0],#[(-34819),(-53251),0,18432,0,(-18432),(-36864),(-18432)]],(-14),(-34819),2^60⟩),(⟨EasternCensus.owner81,false,#[#[196688,(-1594),(-29676),(-57974),(-56754),(-28672),0,202373],#[1673,0,34226,56754,57974,34896,1594,7359]],(-14),0,2^60⟩,⟨EasternCensus.owner81,true,#[#[53073,51694,23022,(-3052),0,29716,58388,53073],#[(-53073),(-58388),(-18137),0,3052,(-18137),(-51694),(-53073)]],(-14),0,2^60⟩)))
def axisTuples5:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[17217,(-1594),(-27923),(-58643),(-57974),(-27254),0,177797],#[(-22903),0,27254,57974,58643,27923,1594,(-17217)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[0,(-25955),(-52539),(-81920),(-78868),(-42713),(-19811),0],#[0,19811,48148,78868,81920,52539,25955,0]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[135414,119030,91227,74843,58459,44187,27803,0],#[(-940982),(-957366),(-985169),(-999441),(-1015825),(-1032209),(-1048593),(-1076396)]],(-14),(-940982),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-68845),(-32768),(-16384),0,30556,46940,83017,99401],#[0,36077,52461,109723,99401,115785,151863,168247]],(-14),99401,2^60⟩))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,255045,156149,487030,193981,534091,393678,580281,165365,3118080,156149,2227200,813519,1041999,151552,411199,411195,1230648,990085,565754,116282,4887552,411195,585486,835382,1372425,193557,6974464,141313,1344315,463310,359700,2124800,6773760,32768,351883,445902,4849664,32768,5152768,32768,1001393,4319232,243384,32768,7275520,193981,411194,411196,1032532,32768,1822017,535181,4963328,411194,411195,32768,8881152,32768,516687,1590317,411196],#[0,2853004,1921479,1536081,1540532,1938848,2888038,0,0,0,893679,600517,603569,893679,1558254,0,1913701,894346,359446,131072,131072,359446,894346,1977399,1538088,600102,131072,0,0,131072,605578,1538088,0,600103,131072,0,0,131072,606797,1547219,1917359,895015,360448,131072,131072,360449,895015,0,0,1553462,895349,602111,605163,895349,1569845,3007827,0,0,1947640,1541765,1549977,1973850,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,bank15,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),bank20,(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank24,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank28,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank30,(Tariff.axes axisTuples5.1.1 axisTuples5.1.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[5,10],#[11],#[],#[13],#[],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069397807095,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091019553537150
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,3052⟩),(5,⟨1,1,334⟩,⟨1,1,0⟩),(7,⟨1,1,1220⟩,⟨1,1,5904⟩),(8,⟨1,1,11180⟩,⟨1,1,5160⟩),(9,⟨1,1,334⟩,⟨1,1,0⟩),(11,⟨1,1,334⟩,⟨1,1,0⟩),(13,⟨1,1,334⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=9 → s≠3 ∧ s≠24 ∧ s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠3 ∧ s≠24 ∧ s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m188,m188,m188,m188,m188,m188,m188,m188,m188,m189,m188,m2,m188,m117,m188,m188,m188,m188,m188,m190,m188,m188,m188,m4,m188,m188,m188,m188,m188,m5,m188,m188,m188,m188,m6,m7,m188,m188,m188,m89,m188,m87,m188,m188,m46,m188,m188,m10,m188,m188,m188,m188,m188,m188,m188,m9,m188,m188,m188,m12,m188,m188,m188,m188]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 3052 #[0,(-10682),(-21364),(-32046),(-42728),(-53410),(-64092),(-74774),(-85456),(-96138)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 334 #[0,(-1169),(-2338),(-3507),(-4676),(-5845),(-7014),(-8183)]) (.straight 1 0 #[0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers30,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-798807),(-804951),(-811095),(-816570),(-822044),(-828188),(-833663),(-839137),(-845281),(-836149),(-842293),(-833161),(-839305),(-830173),(-836317)]) (.tiny #[38202,32058,29341,19101,12957,2717,(-1783),(-20975),(-23692),(-29836),(-40076),(-35625),(-54816),(-23692),(-20975)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 1220 #[0,(-4270),(-8540),(-12810),(-17080),(-21350)]) (.straight 1 5904 #[0,(-20664),(-41328),(-61992),(-82656),(-103320)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 11180 #[0,(-39130),(-78260),(-117390),(-156520)]) (.straight 1 5160 #[0,(-18060),(-36120),(-54180),(-72240)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 334 #[0,(-1169),(-2338),(-3507),(-4676),(-5845)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers51,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[5204,1108,5204,(-8192),(-4096),(-8192),(-4096),(-30175),(-26079),(-30175),(-21588),(-23091),(-27187),(-39475),(-43571)]) (.tiny #[12288,0,(-4096),(-7938),(-12034),(-24322),(-28418),(-32260),(-36356),(-48644),(-52486),(-56582),(-60678),(-64520),(-68616)]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 334 #[0,(-1169),(-2338),(-3507),(-4676),(-5845)]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 334 #[0,(-1169),(-2338),(-3507),(-4676)]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[(-106496),(-81920),(-73728),(-49152),(-40960),(-32768),(-8192),0,24576,32768,40960,65536,73728,98304,106496]) (.tiny #[58047,37174,12598,0,(-24576),(-49152),(-61751),(-86327),(-107199),(-123501),(-148077),(-160676),(-185252),(-123602),(-148178)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[47144,(-5435),(-5435),(-5100),(-4431),(-4096),(-4096),(-3762),(-3427),(-2758),(-2757),(-2423),(-2088),(-1754),54837]) (.straight 1 0 #[0,0,0,(-34206)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[33172,5170,5002,5002,5839,5671,5671,6509,6341,6341,7512,7513,7011,8182,40197]) (.tiny #[186362,160846,160009,160009,160009,160009,160009,160846,160846,160846,160846,160846,160846,161683,187199]) rfl rfl rfl EasternCensus.covers72,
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
PrefixBooks.axes 31 axisTuples5.1.1 axisTuples5.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 axisTuples5.2.1 axisTuples5.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart25737fa039
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,32,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-2968),(-2120),(-1272),(-424),424,1272,2120,2968]),(-83),(-6272),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[42,30,18,6,(-6),(-18),(-30),(-42)]),(-93),536,2^60⟩),(⟨EasternCensus.owner15,false,(Array.replicate 9 #[889,635,381,127,(-127),(-381),(-635),(-889)]),(-72),(-1143),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-6237),(-4455),(-2673),(-891),891,2673,4455,6237]),(-70),6237,2^60⟩)),((⟨EasternCensus.owner29,false,(Array.replicate 8 #[(-9709),(-6935),(-4161),(-1387),1387,4161,6935,9709]),(-60),5548,2^60⟩,⟨EasternCensus.owner29,true,(Array.replicate 8 #[(-98),(-70),(-42),(-14),14,42,70,98]),(-56),0,2^60⟩),(⟨EasternCensus.owner34,false,#[#[(-19553),(-18627),(-21364),(-13963),(-21343),(-22248),(-23153),(-24059)],#[19553,9313,(-927),0,(-905),(-1811),(-2716),(-3621)],#[28435,28672,26624,20480,10240,0,(-10240),1240]],(-6),8192,2^60⟩,⟨EasternCensus.owner34,true,#[#[12780,6144,0,(-6636),(-13271),(-19907),(-26543),(-33178)],#[6636,0,(-6144),(-12780),(-19415),(-26051),(-32687),(-39322)],#[(-1159520),(-1182048),(-1188192),(-1194336),(-1039623),(-1208099),(-1214734),(-1216782)]],(-16),(-1213179),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner40,false,(Array.replicate 5 #[(-14210),(-10150),(-6090),(-2030),2030,6090,10150,14210]),(-37),3566,2^60⟩,⟨EasternCensus.owner40,true,(Array.replicate 5 #[(-12747),(-9105),(-5463),(-1821),1821,5463,9105,12747]),(-49),25209,2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-36050),(-25750),(-15450),(-5150),5150,15450,25750,36050]),(-40),55596,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-28),0,2^60⟩)),((⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-11403),(-8145),(-4887),(-1629),1629,4887,8145,11403]),(-35),(-11496),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-140),(-100),(-60),(-20),20,60,100,140]),(-49),1656,2^60⟩),(⟨EasternCensus.owner58,false,#[#[1504,5600,9137,2135,12550,7378,9084,6301],#[0,(-7002),(-3466),401144,311035,(-2835),(-1129),(-6301)],#[(-6950),(-5243),(-4096),0,630,(-3466),630,23123]],(-26),(-4167),2^60⟩,⟨EasternCensus.owner58,true,#[#[19955,15859,19955,15859,3571,(-525),0,(-4096)],#[28147,24051,361286,20480,16384,4096,8192,4096],#[0,4096,0,15872,15872,(-12288),(-8192),(-12288)]],(-14),24051,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-9709),(-6935),(-4161),(-1387),1387,4161,6935,9709]),(-35),1173,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-98),(-70),(-42),(-14),14,42,70,98]),(-35),2546,2^60⟩),(⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-9709),(-6935),(-4161),(-1387),1387,4161,6935,9709]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-98),(-70),(-42),(-14),14,42,70,98]),(-28),0,2^60⟩)),((⟨EasternCensus.owner67,false,#[#[(-216502),(-224694),(-249270),(-224694),(-200118),(-191926),(-200118),(-204805)],#[(-818017),(-822704),(-830896),(-806320),(-781744),(-475744),(-749989),(-806320)]],(-14),(-1022822),2^60⟩,⟨EasternCensus.owner67,true,#[#[(-17522),(-8192),0,(-8192),(-5846),2346,(-4027),(-12219)],#[2888,(-5304),(-11676),46121,46646,(-9330),0,30039]],(-14),(-9331),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-166717),(-142141),(-133949),(-43596),0,(-76605),(-52029),(-43837)],#[(-841871),(-817295),(-809103),(-784527),(-759951),(-751759),(-727183),(-718991)],#[(-24576),0,8192,32768,57344,65536,90112,98304]],(-28),(-787404),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-217407),(-233782),(-241974),(-263725),(-280100),(-288292),(-304666),(-312858)],#[62693,40941,32749,63259,0,(-21752),(-29944),(-46318)],#[0,(-21752),(-29944),(-46318),(-62693),(-84444),(-92636),(-109011)]],(-14),(-277286),2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner70,false,#[#[(-12567),(-7679),(-7457),0,0,222,5110,7662],#[369274,320347,325234,327803,331864,332913,335465,408112],#[177556,178605,182684,185236,190345,190345,192915,208673]],(-21),514787,2^60⟩,⟨EasternCensus.owner70,true,#[#[465967,466024,466024,466724,466724,466109,466781,466194],#[0,(-69757),(-69057),(-69057),(-69000),(-69000),(-69587),(-68915)],#[14953,(-12917),(-12245),(-2374),0,(-12160),(-12775),4318]],(-21),388288,2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-81123),(-44259),(-19683),2957,9800,0,(-44259),(-47858)],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-61440)]],(-7),(-67299),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-690095),(-653231),(-628655),(-558245),(-591791),(-591791),(-591791),(-591791)],#[(-73728),(-36864),(-12288),170810,0,0,0,24576]],(-21),(-590255),2^60⟩)),((⟨EasternCensus.owner72,false,#[#[(-217932),(-212025),(-203829),(-203646),(-199585),(-195506),(-195284),(-189377)],#[223375,199038,203338,209245,222171,213546,217625,221685],#[(-22648),(-18569),(-7884),(-8362),(-4301),(-222),0,10250]],(-21),(-1),2^60⟩,⟨EasternCensus.owner72,true,#[#[634706,634748,634748,634748,634791,634833,634833,634833],#[41758,0,0,43,85,85,85,28163],#[131750,125427,121030,121030,121072,121115,121855,121115]],(-21),760471,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-381043),(-356467),(-356467),(-331891),(-331891),(-356467),(-405619),(-369537)],#[(-24576),0,0,24576,140987,0,94591,(-122880)]],(-7),(-353395),2^60⟩,⟨EasternCensus.owner74,true,#[#[9257,(-24576),0,27625,24576,24576,0,(-26872)],#[(-975574),(-975574),(-950998),(-847985),(-849293),(-950998),(-984831),(-1033983)]],(-9),(-947926),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner75,false,#[#[(-9179),(-19419),(-9179),(-19419),(-12148),(-1908),0,10240],#[(-19419),(-9179),(-7271),2969,10240,0,10240,0]],(-14),(-9179),2^60⟩,⟨EasternCensus.owner75,true,#[#[67109,50543,47760,37520,38074,48314,45956,56196],#[(-379962),(-369722),(-372080),(-361840),(-361286),(-371526),(-374310),(-384550)]],(-14),(-323767),2^60⟩),(⟨EasternCensus.owner76,false,#[#[465658,494496,465658,472237,476298,474857,497385,474857],#[353747,286163,308691,307250,311310,317890,295362,392585]],(-14),783547,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-3694),18834,51,2329,2329,51,22579,305652],#[(-45107),(-22579),(-51),(-2329),(-2329),0,(-18834),61040]],(-14),0,2^60⟩)),((⟨EasternCensus.owner77,false,#[#[204362,183882,166233,171625,178895,168118,188598,223782],#[(-20480),0,20480,20804,16974,22365,4716,(-15764)]],(-14),188598,2^60⟩,⟨EasternCensus.owner77,true,#[#[0,20480,0,3179,3732,4725,23873,44353],#[(-39627),(-19147),0,993,1546,4725,(-15755),4725]],(-14),4725,2^60⟩),(⟨EasternCensus.owner78,false,#[#[3294,(-148),12140,(-148),7123,19411,23715,22714],#[(-3303),(-4304),0,12288,19559,7271,19559,17898]],(-14),19411,2^60⟩,⟨EasternCensus.owner78,true,#[#[22238,(-553),11735,(-553),0,12288,0,11325],#[(-11878),5658,(-12841),1228,0,(-12288),0,(-12288)]],(-14),(-553),2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner79,false,#[#[(-180477),(-220496),(-275792),(-257360),(-238928),(-220496),(-202064),(-172167)],#[(-73728),(-55296),(-36864),(-18432),0,18432,0,(-55296)]],(-14),(-257360),2^60⟩,⟨EasternCensus.owner79,true,#[#[6086,18432,0,(-33015),(-14583),3849,22281,51909],#[(-18432),0,18432,36864,55296,36864,3849,16195]],(-14),22281,2^60⟩),(⟨EasternCensus.owner81,false,#[#[474297,445625,421703,403437,407498,430026,454824,460968],#[(-6144),0,24798,47326,51387,35006,9199,(-19473)]],(-14),454824,2^60⟩,⟨EasternCensus.owner81,true,#[#[8208,14354,0,(-28672),(-28391),85,18098,(-2506)],#[2506,(-18098),6093,28391,28672,0,(-14354),(-8208)]],(-14),0,2^60⟩)),((⟨EasternCensus.owner82,false,#[#[422130,421049,390329,365756,369817,400537,430248,460968],#[(-39919),(-9199),20512,51232,55293,30720,0,(-1081)]],(-14),421049,2^60⟩,⟨EasternCensus.owner82,true,#[#[43841,25410,0,(-30720),(-30439),281,29155,33126],#[(-33126),(-29155),(-281),30439,30720,0,(-25410),(-43841)]],(-14),0,2^60⟩),(⟨EasternCensus.owner83,false,#[#[31514,15130,(-5341),0,(-24576),(-73728),(-90112),(-110583)],#[105242,88858,68387,73728,2851,0,(-16384),(-36855)]],(-14),(-5341),2^60⟩,⟨EasternCensus.owner83,true,#[#[0,16384,32768,49152,59235,75619,92003,108387],#[(-75619),(-59235),(-42851),(-26467),(-16384),0,16384,32768]],(-14),32768,2^60⟩)))
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140730,259298,158987,471587,193985,525020,396948,621757,168203,3118080,158987,2227200,621762,621764,621758,621763,621759,1293191,621760,621757,621758,4887552,621758,621758,621764,1384560,621759,6974464,621758,621763,465828,621758,2124800,6773760,32768,621758,448420,4849664,32768,5152768,32768,621759,621763,621759,32768,7275520,193985,1135825,621759,1026544,32768,621762,532492,4963328,621758,446188,32768,8881152,32768,465661,621764,1374475],#[0,2849928,1915378,1521662,1524023,1921360,2858095,0,0,0,882917,593915,594196,882965,1527378,0,1925057,887183,352906,131072,131072,352990,887265,1957318,1549248,594752,131072,0,0,131072,598498,1538531,0,598813,131072,0,0,131072,602558,1548576,1935895,897389,361228,131908,131908,361312,897473,0,0,1560451,901467,603114,603395,901552,1563988,2994915,0,2869910,1969585,1560498,1561080,1972460,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank12,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank14,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank20,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),bank24,(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank28,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank30,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2)],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069414584311,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302627786122067967,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206207629393022
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,848⟩,⟨1,1,(-12)⟩),(4,⟨1,1,(-254)⟩,⟨1,1,1782⟩),(5,⟨1,1,2774⟩,⟨1,1,28⟩),(7,⟨1,1,4060⟩,⟨1,1,3642⟩),(8,⟨1,1,10300⟩,⟨1,1,4096⟩),(9,⟨1,1,3258⟩,⟨1,1,40⟩),(11,⟨1,1,2774⟩,⟨1,1,28⟩),(13,⟨1,1,2774⟩,⟨1,1,28⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40 ∧ s≠57) → (i=9 → s≠3 ∧ s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 ∧ s≠57 → chart.extra 44 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠3 ∧ s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m171,m171,m171,m171,m171,m171,m171,m171,m171,m183,m171,m2,m171,m117,m171,m171,m171,m171,m171,m129,m171,m171,m171,m4,m171,m171,m171,m171,m171,m5,m171,m171,m171,m171,m6,m7,m171,m171,m171,m89,m171,m87,m171,m171,m191,m171,m171,m10,m171,m171,m171,m171,m171,m171,m171,m9,m171,m171,m171,m12,m171,m171,m171,m171]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 848 #[0,(-2968),(-5936),(-8904),(-11872),(-14840),(-17808),(-20776),(-23744),(-26712),(-29680),(-32648),(-35616),(-38584),(-41552)]) (.straight 1 (-12) #[0,42,84,126,168,210,252,294,336,378,420,462,504,546,588]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 (-254) #[0,889,1778,2667,3556,4445,5334,6223,7112,8001]) (.straight 1 1782 #[0,(-6237),(-12474),(-18711),(-24948),(-31185),(-37422),(-43659),(-49896),(-56133)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 2774 #[0,(-9709),(-19418),(-29127),(-38836),(-48545),(-58254),(-67963),(-77672)]) (.straight 1 28 #[0,(-98),(-196),(-294),(-392),(-490),(-588),(-686),(-784)]) rfl rfl rfl EasternCensus.covers29,
PrefixBooks.axes 6 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[0,(-10240),(-20480),(-19554),(-22291),(-21364),(-22270),(-23175),(-24080),(-24986),(-24059),(-24964),(-25870),(-26775),(-27680)]) (.tiny #[19416,12780,6144,0,(-6636),(-13271),(-19907),(-26543),(-33178),(-39323),(-45958),(-52594),(-59230),(-65865),(-72500)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 4060 #[0,(-14210),(-28420),(-42630),(-56840),(-71050)]) (.straight 1 3642 #[0,(-12747),(-25494),(-38241),(-50988),(-63735)]) rfl rfl rfl EasternCensus.covers40,
PrefixBooks.axes 8 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 10300 #[0,(-36050),(-72100),(-108150),(-144200)]) (.straight 1 4096 #[0,(-14336),(-28672),(-43008),(-57344)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 3258 #[0,(-11403),(-22806),(-34209),(-45612),(-57015),(-68418)]) (.straight 1 40 #[0,(-140),(-280),(-420),(-560),(-700),(-840)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[1504,(-5498),(-1962),2134,(-4867),(-1331),375,(-4797),(-701),1006,(-4166),6249,1077,2783,0]) (.tiny #[48102,44006,39910,40435,31718,24051,19955,24051,19955,7667,3571,4096,0,4096,0]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 2774 #[0,(-9709),(-19418),(-29127),(-38836),(-48545)]) (.straight 1 28 #[0,(-98),(-196),(-294),(-392),(-490)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 2774 #[0,(-9709),(-19418),(-29127),(-38836)]) (.straight 1 28 #[0,(-98),(-196),(-294),(-392)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.2.1.1 axisTuples2.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-1008588),(-984012),(-975820),(-951244),(-943052),(-918476),(-893900),(-885708),(-861132),(-852940),(-828364),(-803788),(-795596),(-771020),(-762828)]) (.tiny #[(-154714),(-176466),(-192841),(-201033),(-222784),(-239159),(-255534),(-263726),(-285477),(-301852),(-310044),(-326418),(-334610),(-350984),(-359176)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[356707,307780,312667,312890,317777,320346,320569,325456,328008,332086,333135,335687,340575,343127,415774]) (.tiny #[465967,396210,396267,396267,396967,396967,396352,396437,396437,397109,397109,396522,397194,396607,397279]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[5443,(-18894),(-14594),(-8687),(-4608),(-4386),(-307),3753,8054,13961,18039,18262,22341,26401,32308]) (.tiny #[676464,634706,634706,634748,634748,634748,634791,634833,634833,634833,634876,634918,634918,634918,662996]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137601+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart649b26b815
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,57,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[6363,4545,2727,909,(-909),(-2727),(-4545),(-6363)]),(-72),(-8181),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-6363),(-4545),(-2727),(-909),909,2727,4545,6363]),(-70),6363,2^60⟩),(⟨EasternCensus.owner20,false,(Array.replicate 7 #[(-9520),(-6800),(-4080),(-1360),1360,4080,6800,9520]),(-54),6800,2^60⟩,⟨EasternCensus.owner20,true,(Array.replicate 7 #[9520,6800,4080,1360,(-1360),(-4080),(-6800),(-9520)]),(-48),1360,2^60⟩)),((⟨EasternCensus.owner34,false,#[#[15658,9514,3439,(-2705),(-8780),(-14924),0,14924],#[(-15658),(-25898),(-32042),(-38118),(-44262),(-50337),(-35413),(-20489)],#[44987,38912,32768,143908,135716,14336,0,(-14336)]],(-6),18431,2^60⟩,⟨EasternCensus.owner34,true,#[#[(-179867),(-182489),(-188633),(-194777),(-198231),(-204375),(-211351),(-213973)],#[179867,177246,171102,164958,157149,154528,148384,141407],#[(-32011),(-85839),(-87887),0,(-101581),(-104202),(-110346),(-118155)]],(-16),(-124873),2^60⟩),(⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-27699),(-19785),(-11871),(-3957),3957,11871,19785,27699]),(-28),(-3818),2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner56,false,#[#[0,45056,407523,310435,131072,143360,147456,151552],#[(-131072),(-86016),(-49152),23076,0,12288,16384,20480]],(-26),167936,2^60⟩,⟨EasternCensus.owner56,true,#[#[(-1081505),(-1101985),(-1114273),(-1126561),(-1109342),(-1126561),(-1138849),(-887739)],#[36864,40960,36864,24576,12288,0,(-20480),(-40960)]],(-8),(-1085601),2^60⟩),(⟨EasternCensus.owner68,false,#[#[(-101927),135128,(-72349),(-14907),(-29578),(-21386),0,8192],#[(-2078438),(-2057053),(-2048861),(-2027475),(-2006089),(-1997897),(-1976511),(-1968319)],#[(-21386),0,8192,32768,50964,59156,80541,88733]],(-28),(-1981514),2^60⟩,⟨EasternCensus.owner68,true,#[#[(-563568),(-595138),(-619714),(-655021),(-682853),(-627136),(-738999),(-770568)],#[977569,949737,914429,889853,862022,826714,802138,770568],#[27832,0,(-35308),(-59884),(-87715),(-123023),(-147599),(-177127)]],(-14),204460,2^60⟩)),((⟨EasternCensus.owner70,false,#[#[143510,143510,143510,143510,143510,143510,143510,143510],#[(-3372),(-3372),(-3372),(-3372),(-3372),(-3372),(-3372),(-3372)],#[(-131372),(-144234),(-144234),(-144234),(-144234),(-144234),(-144234),(-128653)]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[0,0,0,0,0,0,0,0],#[(-53821),(-53821),(-53821),(-53821),(-53821),(-53821),(-53821),0],#[12861,0,0,0,0,0,0,12861]],(-21),(-49725),2^60⟩),(⟨EasternCensus.owner71,false,#[#[(-23868),708,25284,37572,53956,25284,708,0],#[(-61440),(-36864),(-12288),0,0,(-12288),(-36864),7019]],(-7),(-22332),2^60⟩,⟨EasternCensus.owner71,true,#[#[(-1214743),(-1177879),(-1153303),(-1092322),(-1068195),(-1116439),(-1104151),(-1091433)],#[(-1512357),(-1475493),(-1450917),(-1438199),(-1425911),(-1413623),(-1413623),(-1389047)]],(-21),(-2528526),2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[0,0,0,0,0,0,0,0],#[29245,0,0,0,0,0,0,19677],#[(-208172),(-196458),(-208172),(-208172),(-205453),(-205453),(-208172),(-205453)]],(-21),(-203564),2^60⟩,⟨EasternCensus.owner72,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,12288,0,0,0,29245],#[0,8995,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-57573),(-12517),0,24576,27296,0,3794,(-38535)],#[(-82149),0,(-24576),0,0,(-24576),65234,(-147456)]],(-7),(-54501),2^60⟩,⟨EasternCensus.owner74,true,#[#[0,0,41255,65831,82149,73728,49152,0],#[(-1292588),(-1284691),(-1243436),(-1056397),(-1218860),(-1218860),(-1243436),(-1292588)]],(-9),(-1215788),2^60⟩)),((⟨EasternCensus.owner75,false,#[#[10240,0,10240,17269,27509,37749,27509,37749],#[(-719607),(-709367),(-719607),(-709367),(-699127),(-692098),(-681858),(-692098)]],(-14),(-681858),2^60⟩,⟨EasternCensus.owner75,true,#[#[0,10240,0,(-10240),6078,16318,6078,7520],#[0,1442,(-8798),7520,17760,7520,(-2720),7520]],(-14),7520,2^60⟩),(⟨EasternCensus.owner76,false,#[#[145558,174230,145558,139414,139414,145558,168086,451955],#[0,(-36864),0,(-8192),(-8192),0,(-36864),0]],(-14),131222,2^60⟩,⟨EasternCensus.owner76,true,#[#[65536,43008,14336,8192,8192,14336,43008,65536],#[(-65536),(-36864),0,(-8192),(-8192),0,(-36864),(-65536)]],(-14),0,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[(-116052),(-136532),(-151369),(-171849),(-164329),(-184809),(-164329),(-116052)],#[0,(-76111),(-55631),(-76111),(-68590),(-89070),(-103907),(-124387)]],(-14),(-240440),2^60⟩,⟨EasternCensus.owner77,true,#[#[(-40960),(-20480),0,679,21159,14942,35422,76956],#[(-40960),(-20480),0,(-6217),53527,14942,35422,55902]],(-14),14942,2^60⟩),(⟨EasternCensus.owner78,false,#[#[0,(-5538),6750,(-5538),6750,19038,6750,19038],#[(-24576),(-12288),(-24576),(-12288),0,(-12288),0,7029]],(-14),(-5538),2^60⟩,⟨EasternCensus.owner78,true,#[#[(-314603),(-326891),(-279328),(-326891),(-310572),(-272840),(-310572),(-307083)],#[(-9339),(-5849),(-18137),(-1819),12517,(-1819),10469,0]],(-14),(-316422),2^60⟩)),((⟨EasternCensus.owner79,false,#[#[(-513004),(-597594),(-579162),(-560730),(-542298),(-523866),(-505434),(-477902)],#[(-55296),(-36864),(-18432),0,18432,36864,55296,36864]],(-14),(-542298),2^60⟩,⟨EasternCensus.owner79,true,#[#[29646,14540,(-3892),(-36864),(-18432),0,18432,0],#[(-18432),(-36864),(-18432),0,18432,0,(-32972),(-48078)]],(-14),(-18432),2^60⟩),(⟨EasternCensus.owner81,false,#[#[37667,45056,16384,0,0,16384,45056,40387],#[(-24003),(-28672),0,16384,16384,0,(-28672),(-21283)]],(-14),16384,2^60⟩,⟨EasternCensus.owner81,true,#[#[97881,102550,73878,57494,57494,73878,102550,97881],#[(-122156),(-126826),(-98154),(-81770),(-81770),(-98154),(-126826),(-122156)]],(-14),(-24276),2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[123833,106646,75926,45206,45206,75926,106646,126553],#[(-238319),(-218412),(-187692),(-156972),(-156972),(-187692),(-218412),(-235599)]],(-14),(-111766),2^60⟩,⟨EasternCensus.owner82,true,#[#[207421,30720,0,(-30720),(-30720),0,30720,61440],#[(-10813),19907,50627,81347,81347,56771,19907,0]],(-14),50627,2^60⟩),(⟨EasternCensus.owner83,false,#[#[104434,88050,71666,55282,38898,0,(-16384),(-32768)],#[137202,120818,104434,88050,49152,32768,16384,0]],(-14),104434,2^60⟩,⟨EasternCensus.owner83,true,#[#[(-59900),(-16384),0,16384,89223,80293,123809,140193],#[(-59900),(-16384),0,54804,63909,80293,123809,140193]],(-14),80293,2^60⟩))
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank15:Tariff:=.one ⟨#[29,44,59],7,(-5)⟩ 14
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,255310,163808,299158,183296,536389,391168,2150400,164864,3118080,155648,2227200,806279,299159,299158,299165,178688,299159,992706,608919,299158,4887552,299157,299158,299158,1350386,299158,6974464,299158,299159,460800,299159,573252,6773760,32768,408576,443392,4849664,32768,5152768,32768,299158,4319232,284672,32768,7275520,183296,1072760,299158,1014546,32768,299160,541090,4963328,299158,299158,32768,8881152,32768,299159,299161,1439242],#[0,2842671,1915978,0,1540670,1937749,2883926,0,0,0,897024,602112,602112,897024,1552729,0,1917503,897024,360448,131072,131072,360448,897024,1980915,1540670,602112,131072,0,0,131072,602112,1540670,1543390,602112,131072,0,0,131072,602112,1550910,1948346,897024,360448,131072,131072,360448,897024,0,0,1565148,897024,602112,602112,897024,1569040,3002408,0,0,1962182,1543392,1559710,1983956,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank7,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank9,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),bank11,bank12,bank13,bank14,bank15,(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17870283317094383615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4395091023848504438
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1818)⟩,⟨1,1,1818⟩),(5,⟨1,1,2720⟩,⟨1,1,(-2720)⟩),(8,⟨1,1,12288⟩,⟨1,1,7914⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=34 → s≠24 ∧ s≠32 ∧ s≠59) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠24 ∧ s≠32 ∧ s≠59 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h34
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m192,m192,m192,m192,m192,m192,m192,m192,m192,m16,m192,m2,m192,m117,m192,m192,m192,m192,m192,m193,m192,m192,m192,m4,m192,m192,m192,m192,m192,m5,m192,m192,m192,m192,m194,m7,m192,m192,m192,m89,m192,m87,m192,m192,m46,m192,m192,m10,m192,m192,m192,m192,m192,m192,m192,m9,m192,m192,m192,m12,m192,m192,m192,m192]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-1818) #[0,6363,12726,19089,25452,31815,38178,44541,50904,57267]) (.straight 1 1818 #[0,(-6363),(-12726),(-19089),(-25452),(-31815),(-38178),(-44541),(-50904),(-57267)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 2720 #[0,(-9520),(-19040),(-28560),(-38080),(-47600),(-57120),(-66640)]) (.straight 1 (-2720) #[0,9520,19040,28560,38080,47600,57120,66640]) rfl rfl rfl EasternCensus.covers20,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[0,(-10240),(-16384),(-22528),(-28604),(-34748),(-40823),(-46967),(-53042),(-59186),(-65261),(-50337),(-35413),(-20489),(-5565)]) (.tiny #[0,(-2622),(-8766),(-14910),(-22718),(-25340),(-31484),(-38460),(-41082),(-47226),(-54202),(-56824),(-62968),(-69944),(-72566)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 7914 #[0,(-27699),(-55398),(-83097),(-110796)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[(-2180365),(-2158980),(-2150788),(-2129402),(-2121210),(-2099824),(-2078439),(-2070247),(-2048861),(-2040669),(-2019283),(-1997897),(-1989705),(-1968319),(-1960127)]) (.tiny #[414001,382431,350861,319291,294715,259408,231576,207000,171693,143861,115547,87715,56146,31569,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,143510,140138,(-4096)]) (.straight 1 0 #[0,0,(-53821),(-53821)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,0,0,(-208172)]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart649b26b815
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94959c41ff
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner4,false,(Array.replicate 14 #[(-336),(-240),(-144),(-48),48,144,240,336]),(-83),(-256),2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[336,240,144,48,(-48),(-144),(-240),(-336)]),(-93),704,2^60⟩),(⟨EasternCensus.owner19,false,(Array.replicate 8 #[(-4403),(-3145),(-1887),(-629),629,1887,3145,4403]),(-68),7548,2^60⟩,⟨EasternCensus.owner19,true,(Array.replicate 8 #[(-133),(-95),(-57),(-19),19,57,95,133]),(-50),(-114),2^60⟩)),((⟨EasternCensus.owner34,false,#[#[14336,8192,6144,0,(-2048),(-6144),(-8192),(-12288)],#[(-336228),(-338276),(-344420),(-346468),(-350564),(-352612),(-356708),(-360804)],#[2048,0,(-6144),49986,(-14336),(-20480),(-30720),(-45056)]],(-6),(-334180),2^60⟩,⟨EasternCensus.owner34,true,#[#[52534,50486,47104,45056,36026,28672,3382,0],#[18432,5430,2048,0,(-3382),(-16384),(-19766),(-45056)],#[24576,2048,0,(-6144),76864,(-30720),(-45056),(-47104)]],(-16),9526,2^60⟩),(⟨EasternCensus.owner39,false,(Array.replicate 6 #[(-1197),(-855),(-513),(-171),171,513,855,1197]),(-45),1878,2^60⟩,⟨EasternCensus.owner39,true,(Array.replicate 6 #[(-798),(-570),(-342),(-114),114,342,570,798]),(-49),2220,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-34272),(-24480),(-14688),(-4896),4896,14688,24480,34272]),(-40),53056,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-29603),(-21145),(-12687),(-4229),4229,12687,21145,29603]),(-28),(-4362),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-10269),(-7335),(-4401),(-1467),1467,4401,7335,10269]),(-35),(-10200),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-686),(-490),(-294),(-98),98,294,490,686]),(-49),2124,2^60⟩)),((⟨EasternCensus.owner56,false,#[#[(-577343),181522,0,(-42760),(-446271),(-433983),(-429887),(-433983)],#[0,2239,39103,88255,88255,100543,104639,100543]],(-26),(-329344),2^60⟩,⟨EasternCensus.owner56,true,#[#[20480,0,8713,19382,8713,4617,(-7671),(-28151)],#[(-226787),(-230883),(-222170),(-218074),(-189173),(-234458),(-254938),(-275418)]],(-8),(-218074),2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1197),(-855),(-513),(-171),171,513,855,1197]),(-35),2389,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-798),(-570),(-342),(-114),114,342,570,798]),(-35),2446,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1197),(-855),(-513),(-171),171,513,855,1197]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-798),(-570),(-342),(-114),114,342,570,798]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[144789,136597,112021,120213,144789,152981,144789,152657],#[(-451934),(-444066),(-452258),(-422795),(-419490),(-102829),(-419490),(-444066)]],(-14),(-299277),2^60⟩,⟨EasternCensus.owner67,true,#[#[6154,6973,(-1219),0,8516,16708,15546,16613],#[(-8421),(-7354),(-8516),0,8192,9411,1219,38935]],(-14),8192,2^60⟩)),((⟨EasternCensus.owner68,false,#[#[85430,1424,9616,51738,26000,34192,42384,50576],#[(-16384),(-8192),0,8192,16384,24576,32768,40960],#[(-57344),(-49152),(-40960),(-16384),40340,(-16384),(-8192),0]],(-28),34192,2^60⟩,⟨EasternCensus.owner68,true,#[#[57344,32768,24576,0,(-27799),(-64999),(-73191),(-1162)],#[(-356338),(-384137),(-392329),(-365212),(-441481),(-481904),(-490096),(-514672)],#[0,(-27799),(-35991),(-60567),(-58026),(-125566),(-133758),(-158334)]],(-14),(-476935),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-3829),(-3829),(-3620),(-2019),(-2019),(-2019),(-1753),(-1543)],#[(-2077),(-2077),(-476),(-267),(-76),(-267),0,1334],#[9164,(-1810),(-476),(-210),0,0,0,17356]],(-21),(-1),2^60⟩,⟨EasternCensus.owner70,true,#[#[838818,839142,839218,839294,839294,839294,851506,839770],#[(-53934),(-53934),(-53858),(-53458),(-53458),(-53458),(-53381),0],#[11545,(-476),(-476),(-76),0,0,0,12917]],(-21),789456,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner71,false,#[#[(-52814),(-24576),0,12288,23148,0,(-24576),(-15121)],#[8626,36864,61440,73728,126382,61440,36864,0]],(-7),22450,2^60⟩,⟨EasternCensus.owner71,true,#[#[0,36864,73728,98304,124934,110592,98304,122880],#[0,36864,61440,86016,98304,98304,86016,122880]],(-21),198144,2^60⟩),(⟨EasternCensus.owner72,false,#[#[(-591165),(-589698),(-590479),(-588993),(-588936),(-588879),(-588879),(-588174)],#[582880,582099,583566,584271,584328,584328,584385,614276],#[(-57),0,1486,2172,2172,2229,2305,7811]],(-21),0,2^60⟩,⟨EasternCensus.owner72,true,#[#[1398486,1398486,1398429,1398429,1398543,1398543,1398486,1398239],#[27910,(-248),(-305),57,12402,0,(-248),28615],#[(-3582),0,(-3220),(-3277),(-3524),(-3410),(-3410),(-2210)]],(-21),1399321,2^60⟩)),((⟨EasternCensus.owner74,false,#[#[(-3196),21380,48414,72990,72990,48414,(-738),2748],#[(-76186),(-49152),(-24576),0,0,(-24576),(-73728),(-84902)]],(-7),(-124),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-48923),(-15993),8583,25205,25205,24576,0,(-49152)],#[(-48923),(-49552),(-32930),0,110090,24576,0,62]],(-9),(-21275),2^60⟩),(⟨EasternCensus.owner75,false,#[#[0,(-10240),0,(-6465),2984,13224,4696,14936],#[(-14936),(-4696),(-13224),(-2984),6465,0,10240,0]],(-14),0,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-841),0,(-724),(-10964),(-676),9564,8840,7618],#[(-7618),(-8840),(-9564),2734,10964,724,0,841]],(-14),0,2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner76,false,#[#[1144770,1173366,1144770,1150485,1150485,1144770,1167298,1453075],#[(-22528),0,22528,16813,16813,22528,0,83101]],(-14),1167298,2^60⟩,⟨EasternCensus.owner76,true,#[#[(-705),(-280443),(-302971),(-297255),(-297255),(-302971),(-274375),0],#[54534,(-22528),0,(-5715),(-5715),0,(-22528),55239]],(-14),(-302971),2^60⟩),(⟨EasternCensus.owner77,false,#[#[570940,530208,511595,510643,519178,508033,487553,467073],#[52105,31625,11145,0,8535,7582,(-11031),(-31511)]],(-14),519177,2^60⟩,⟨EasternCensus.owner77,true,#[#[(-20480),0,17184,56201,17184,37664,56658,77138],#[(-39474),(-18994),0,20480,0,20480,37664,58144]],(-14),37664,2^60⟩)),((⟨EasternCensus.owner78,false,#[#[369521,366749,367575,359062,368511,380799,385400,384457],#[(-14936),(-15879),(-11278),1010,10459,1946,2772,0]],(-14),369521,2^60⟩,⟨EasternCensus.owner78,true,#[#[14336,0,41493,(-1829),10507,22795,10507,22795],#[(-22795),(-10507),(-22795),(-6401),1829,(-5759),0,(-12288)]],(-14),0,2^60⟩),(⟨EasternCensus.owner79,false,#[#[36864,18432,(-36864),(-18432),0,15550,54234,79925],#[(-38683),0,18432,33982,52414,70846,52414,(-2882)]],(-14),33982,2^60⟩,⟨EasternCensus.owner79,true,#[#[40322,(-16602),(-35034),(-90330),(-35034),0,18432,49670],#[(-18432),0,35034,90330,108762,90330,35034,16602]],(-14),18432,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × (AxisPrices × AxisPrices)):=(((⟨EasternCensus.owner81,false,#[#[1417016,1426389,1397717,1379485,1379485,1408157,1426618,1426122],#[(-46637),(-47133),(-28672),0,0,(-16575),(-46904),(-37531)]],(-14),1379485,2^60⟩,⟨EasternCensus.owner81,true,#[#[(-587285),(-583247),(-611919),(-630379),(-630151),(-611519),(-583247),(-382600)],#[586581,583247,611519,630151,630379,611919,583247,587285]],(-14),0,2^60⟩),(⟨EasternCensus.owner82,false,#[#[877063,846343,815623,790857,790857,828025,846343,870424],#[455813,479894,509852,535381,535381,510614,479894,449174]],(-14),1326237,2^60⟩,⟨EasternCensus.owner82,true,#[#[(-705),(-21242),(-50076),(-76729),(-76729),(-46009),(-21242),0],#[0,21242,46009,76729,76729,50076,21242,705]],(-14),0,2^60⟩)),(⟨EasternCensus.owner83,false,#[#[27199,10815,0,16384,0,(-49152),(-65536),(-67540)],#[0,(-2004),(-18388),(-27199),(-83924),(-67540),(-78355),(-94739)]],(-14),(-67540),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-16384),0,16384,32768,109037,98304,114688,131072],#[(-16384),0,16384,65536,81920,98304,114688,131072]],(-14),114688,2^60⟩))
def bank4:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140480,249932,157554,535963,184113,532745,398860,2150400,165681,3118080,156465,2227200,992925,992921,992923,992924,992922,858436,992924,586618,992923,4887552,992924,992922,856998,1342156,992923,6974464,992923,992921,462056,302974,584968,6773760,32768,992923,444648,4849664,32768,5152768,32768,992924,992931,324089,32768,7275520,184113,992925,443567,1009389,32768,1960164,533769,4963328,507618,992923,32768,8881152,32768,992923,1532262,1281108],#[0,2851660,1920942,0,1536423,1938661,2889242,0,0,0,894475,602036,602036,894871,1536497,0,1924827,895995,358776,131072,131072,359460,896545,1973149,1539262,602036,131072,0,0,131072,602036,1539963,1539700,602036,131072,0,0,131072,602036,1549754,1939077,896757,360372,131072,131072,360486,896757,0,0,1543167,896757,602036,602264,897062,1578693,3010473,0,2852945,1954632,1545300,1553758,1972978,0,0],#[.parity,.parity,bank2,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank4,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),bank12,(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank14,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),bank20,(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),bank24,(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),bank28,(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),bank30,(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),(Tariff.axes axisTuples5.2.1 axisTuples5.2.2)],#[#[],#[],#[3],#[],#[5],#[3,6],#[7],#[8],#[3,9],#[],#[11],#[],#[13],#[],#[3,5,15],#[8,16],#[17],#[3,6,9,18],#[19],#[5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[7,14,28],#[29],#[],#[31],#[8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17870283317094383615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18302627786122067967,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924360310
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,96⟩,⟨1,1,(-96)⟩),(5,⟨1,1,1258⟩,⟨1,1,38⟩),(7,⟨1,1,342⟩,⟨1,1,228⟩),(8,⟨1,1,9792⟩,⟨1,1,8458⟩),(9,⟨1,1,2934⟩,⟨1,1,196⟩),(11,⟨1,1,342⟩,⟨1,1,228⟩),(13,⟨1,1,342⟩,⟨1,1,228⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40 ∧ s≠57) → (i=34 → s≠24 ∧ s≠32 ∧ s≠59) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 ∧ s≠57 → chart.extra 44 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠24 ∧ s≠32 ∧ s≠59 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h34
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m195,m195,m195,m195,m195,m195,m195,m195,m195,m16,m195,m2,m195,m117,m195,m195,m195,m195,m195,m143,m195,m195,m195,m4,m195,m195,m195,m195,m195,m5,m195,m195,m195,m195,m196,m7,m195,m195,m195,m89,m195,m87,m195,m195,m197,m195,m195,m10,m195,m195,m195,m195,m195,m195,m195,m9,m195,m195,m195,m12,m195,m195,m195,m195]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 96 #[0,(-336),(-672),(-1008),(-1344),(-1680),(-2016),(-2352),(-2688),(-3024),(-3360),(-3696),(-4032),(-4368),(-4704)]) (.straight 1 (-96) #[0,336,672,1008,1344,1680,2016,2352,2688,3024,3360,3696,4032,4368,4704]) rfl rfl rfl EasternCensus.covers4,
BoundBooks.ordinary 4 bank4,
PrefixBooks.axes 5 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 1258 #[0,(-4403),(-8806),(-13209),(-17612),(-22015),(-26418),(-30821),(-35224)]) (.straight 1 38 #[0,(-133),(-266),(-399),(-532),(-665),(-798),(-931),(-1064)]) rfl rfl rfl EasternCensus.covers19,
PrefixBooks.axes 6 axisTuples0.2.1.1 axisTuples0.2.1.2 (.tiny #[(-321892),(-328036),(-330084),(-336228),(-338276),(-344420),(-346468),(-350564),(-352612),(-356708),(-360804),(-362852),(-366948),(-368996),(-373092)]) (.tiny #[70966,57964,54582,52534,49152,36150,21814,7478,5430,2048,0,(-13002),(-16384),(-41674),(-45056)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 342 #[0,(-1197),(-2394),(-3591),(-4788),(-5985),(-7182)]) (.straight 1 228 #[0,(-798),(-1596),(-2394),(-3192),(-3990),(-4788)]) rfl rfl rfl EasternCensus.covers39,
PrefixBooks.axes 8 axisTuples1.1.1.1 axisTuples1.1.1.2 (.straight 1 9792 #[0,(-34272),(-68544),(-102816),(-137088)]) (.straight 1 8458 #[0,(-29603),(-59206),(-88809),(-118412)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 2934 #[0,(-10269),(-20538),(-30807),(-41076),(-51345),(-61614)]) (.straight 1 196 #[0,(-686),(-1372),(-2058),(-2744),(-3430),(-4116)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples1.2.1.1 axisTuples1.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
PrefixBooks.axes 11 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 342 #[0,(-1197),(-2394),(-3591),(-4788),(-5985)]) (.straight 1 228 #[0,(-798),(-1596),(-2394),(-3192),(-3990)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 342 #[0,(-1197),(-2394),(-3591),(-4788)]) (.straight 1 228 #[0,(-798),(-1596),(-2394),(-3192)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.1.2.1 axisTuples2.1.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 8192 #[0,(-6768),(-23152),(-80496)]) (.tiny #[(-298994),(-326793),(-351369),(-359561),(-384137),(-424560),(-449136),(-457328),(-481904),(-509703),(-546903),(-555095),(-579671),(-587863),(-515834)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[(-5906),(-5906),(-5906),(-5697),(-4096),(-4096),(-4096),(-3887),(-3620),(-2286),(-2286),(-2020),(-1810),(-1543),(-209)]) (.tiny #[784884,784884,784960,785284,785360,785360,785360,785436,785836,785836,785836,785913,786312,786389,839770]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[(-8285),(-9066),(-7599),(-8380),(-6913),(-6837),(-6780),(-6780),(-6094),(-4608),(-4551),(-4551),(-4494),(-3789),26102]) (.tiny #[1426396,1398238,1398181,1398181,1398124,1398124,1398238,1398238,1397991,1397934,1398295,1398295,1398238,1397991,1426854]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart94959c41ff
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0645f2e60e
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,24,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner15,false,(Array.replicate 9 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-72),(-9216),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),7168,2^60⟩),(⟨EasternCensus.owner34,false,#[#[20480,17920,15360,12800,10240,7680,5120,2560],#[15360,12800,10240,7680,5120,2560,0,(-2560)],#[16384,16896,14848,8704,6144,0,(-10240),19602]],(-6),44032,2^60⟩,⟨EasternCensus.owner34,true,#[#[1144466,1136274,1130130,1119890,1134226,1101458,1091218,1141906],#[(-1144466),(-1154706),(-1162898),(-1171090),(-1179282),(-1187474),(-1197714),(-1210002)],#[59392,45056,38912,32768,22528,8192,0,(-2048)]],(-16),(-26624),2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-40),65536,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-19712),(-14080),(-8448),(-2816),2816,8448,14080,19712]),(-28),(-1536),2^60⟩),(⟨EasternCensus.owner56,false,#[#[400018,935205,432786,436882,635538,473746,400018,371346],#[523922,544402,556690,560786,560786,544402,523922,495250]],(-20),932132,2^60⟩,⟨EasternCensus.owner56,true,#[#[30720,(-6144),(-2048),0,5632,0,12288,16384],#[(-16384),(-4096),0,(-4096),0,2048,6144,2048]],(-14),0,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner67,false,#[#[32256,11410,0,(-8192),0,24576,32768,39936],#[191122,195730,220306,228498,250514,228498,220306,208896]],(-14),228498,2^60⟩,⟨EasternCensus.owner67,true,#[#[767634,739986,748178,756370,764050,781458,789650,796306],#[(-39936),(-33280),(-15872),0,0,8192,16384,8192]],(-14),756370,2^60⟩),(⟨EasternCensus.owner68,false,#[#[762917,785737,793929,835182,824942,833134,855954,864146],#[(-762917),(-740096),(-731904),(-709083),(-700891),(-692699),(-669879),(-661687)],#[282587,305408,313600,338176,346368,352805,375625,383817]],(-28),485046,2^60⟩,⟨EasternCensus.owner68,true,#[#[(-118491),(-137874),(-157257),(-176640),(-197120),(-216503),(-155136),(-137435)],#[118491,98011,78629,59246,39863,19383,0,(-18286)],#[136777,117394,98011,89819,65243,38766,19383,0]],(-14),(-12289),2^60⟩)),((⟨EasternCensus.owner70,false,#[#[(-1130130),(-1130130),(-1130130),(-1130130),(-1130130),(-1130130),(-1130130),(-1130130)],#[(-60416),(-60416),(-60416),(-60416),(-60416),(-60416),(-60416),0],#[1205906,1186450,1186450,1205906,1205906,1186450,1186450,1205906]],(-21),0,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-1338002),(-1325714),(-1338002),(-1338002),(-1338002),(-1338002),(-1338002),(-1074834)],#[1394322,1333906,1333906,1333906,1333906,1333906,1333906,1394322],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩),(⟨EasternCensus.owner71,false,#[#[1495845,1508133,1532709,1544997,1547557,1532709,1508133,1521445],#[(-24576),0,12288,24576,24576,12288,(-12288),(-49152)]],(-7),1521957,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-98304),(-61440),(-24576),0,54784,12288,12288,44032],#[(-68608),(-31744),0,197266,36864,36864,36864,73728]],(-21),50688,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner72,false,#[#[324608,110592,110592,110592,110592,110592,110592,110592],#[35840,0,0,0,18432,0,0,35840],#[0,0,0,0,0,0,4974,0]],(-21),115200,2^60⟩,⟨EasternCensus.owner72,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,4754,0]],(-21),4608,2^60⟩),(⟨EasternCensus.owner74,false,#[#[(-69266),(-44690),(-24576),0,0,(-24576),(-73728),(-69266)],#[(-24576),0,20114,44690,44690,20114,(-29038),(-16896)]],(-7),(-21504),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-69266),(-73728),(-24576),0,0,0,(-19822),(-69266)],#[0,0,49152,73728,155282,69266,44690,59904]],(-9),3072,2^60⟩)),((⟨EasternCensus.owner75,false,#[#[7534,(-10240),0,(-10240),(-10240),0,4974,15214],#[0,10240,15214,25454,27502,15214,25454,22016]],(-14),15214,2^60⟩,⟨EasternCensus.owner75,true,#[#[(-2706),(-12946),(-17920),(-28160),(-20480),(-10240),0,(-2706)],#[(-15214),(-17920),(-7680),2560,10240,0,(-4974),(-15214)]],(-14),(-17920),2^60⟩),(⟨EasternCensus.owner76,false,#[#[0,28672,0,2048,2048,0,22528,304128],#[0,22528,45056,43008,43008,45056,22528,101376]],(-14),45056,2^60⟩,⟨EasternCensus.owner76,true,#[#[1488530,1511058,1488530,1490578,1490578,1488530,1517202,1792658],#[0,(-78848),(-56320),(-58368),(-58368),(-56320),(-78848),0]],(-14),1432210,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner77,false,#[#[22016,(-20480),0,7168,7168,0,16896,29696],#[(-29696),(-16896),0,(-7168),(-7168),0,20480,0]],(-14),0,2^60⟩,⟨EasternCensus.owner77,true,#[#[1224338,1181842,1161362,1140882,1209490,1183378,1203858,1224338],#[(-62976),(-42496),(-22016),23552,20480,0,(-20480),(-40960)]],(-14),1161362,2^60⟩),(⟨EasternCensus.owner78,false,#[#[11264,(-12288),0,(-12288),(-12288),(-5632),6656,18944],#[(-31232),(-18944),(-6656),0,0,(-12288),0,(-12288)]],(-14),(-12288),2^60⟩,⟨EasternCensus.owner78,true,#[#[16896,4608,0,(-12288),(-4608),7680,19968,18944],#[0,(-1024),11264,30720,33280,18944,14336,2048]],(-14),18944,2^60⟩)),((⟨EasternCensus.owner79,false,#[#[47616,15506,0,18432,0,(-18432),36864,55296],#[(-330094),(-274798),(-256366),(-274798),(-293230),(-274798),(-290304),(-308736)]],(-14),(-274798),2^60⟩,⟨EasternCensus.owner79,true,#[#[821906,790016,774290,755858,774290,792722,811154,803474],#[4974,(-2706),15726,34158,52590,34158,18432,0]],(-14),808448,2^60⟩),(⟨EasternCensus.owner81,false,#[#[230400,28672,6144,(-22528),(-22528),0,28672,23552],#[1180306,1175186,1203858,1226386,1226386,1197714,1175186,1180306]],(-14),1203858,2^60⟩,⟨EasternCensus.owner81,true,#[#[1663634,1461906,1433234,1410706,1410706,1433234,1461906,1490578],#[(-28672),0,28672,51200,51200,28672,0,5120]],(-14),1461906,2^60⟩)))
def axisTuples4:((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)):=((⟨EasternCensus.owner82,false,#[#[1493650,1474194,1443474,1412754,1412754,1443474,1474194,1651346],#[0,19456,50176,80896,80896,50176,19456,0]],(-14),1493650,2^60⟩,⟨EasternCensus.owner82,true,#[#[19456,0,(-30720),(-61440),(-61440),(-30720),0,19456],#[1099410,1118866,1149586,1180306,1180306,1149586,1118866,1099410]],(-14),1118866,2^60⟩),(⟨EasternCensus.owner83,false,#[#[16384,0,(-16384),(-32768),(-49152),(-64000),(-80384),(-117614)],#[0,(-16384),(-53614),(-68462),(-84846),(-101230),(-117614),(-133998)]],(-14),(-117614),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-38327),0,16384,81920,101303,94135,110519,126903],#[(-148846),(-132462),(-116078),(-61733),(-37157),(-38327),0,16384]],(-14),(-21943),2^60⟩))
def bank5:Tariff:=.parity
def bank7:Tariff:=.parity
def bank9:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,256000,155648,1635986,183296,538880,397312,2150400,164864,3118080,155648,2227200,1635986,1635987,(-2312484),1635988,293888,1635987,898414,570734,1635986,4887552,1635986,615936,1635986,1418387,1635986,6974464,1635986,719946,466944,1635986,583680,6773760,32768,414720,449536,4849664,32768,5152768,32768,1011713,1635988,293888,32768,7275520,183296,1635987,1635986,1029121,32768,1635987,532480,4963328,506880,1635986,32768,8881152,32768,1635986,1635987,1635987],#[0,2848109,1924607,1541120,1541120,1948671,2892799,0,0,0,890880,602112,602112,890880,1545874,0,1929727,890880,360448,131072,131072,360448,890880,1977855,0,602112,131072,0,0,131072,602112,1541120,1541120,602112,131072,0,0,131072,602112,1541120,1917952,890880,360448,131072,131072,360448,890880,0,0,1546094,890880,602112,602112,890880,1567232,2934637,0,2858860,1946038,1541120,1548800,1987583,0,0],#[.parity,.parity,bank2,bank3,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),bank5,(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),bank7,(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),bank9,(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),bank11,bank12,bank13,bank14,(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),bank20,(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),bank24,(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),bank28,(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank30,(Tariff.axes axisTuples4.1.1 axisTuples4.1.2),(Tariff.axes axisTuples4.2.1 axisTuples4.2.2)],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17870283317094383615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197923839,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211907583102
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-2048)⟩,⟨1,1,2048⟩),(8,⟨1,1,12288⟩,⟨1,1,5632⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40) → (i=34 → s≠24 ∧ s≠32 ∧ s≠59) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 → chart.extra 44 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠24 ∧ s≠32 ∧ s≠59 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h34
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m168,m168,m168,m168,m168,m168,m168,m168,m168,m62,m168,m2,m168,m117,m168,m168,m168,m168,m168,m138,m168,m168,m168,m4,m168,m168,m168,m168,m168,m5,m168,m168,m168,m168,m198,m7,m168,m168,m168,m89,m168,m87,m168,m168,m170,m168,m168,m10,m168,m168,m168,m168,m168,m168,m168,m9,m168,m168,m168,m12,m168,m168,m168,m168]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 (-2048) #[0,7168,14336,21504,28672,35840,43008,50176,57344,64512]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 axisTuples0.1.2.1 axisTuples0.1.2.2 (.tiny #[35840,33280,30720,28160,25600,23040,20480,17920,15360,12800,10240,7680,5120,2560,0]) (.tiny #[0,(-10240),(-18432),(-26624),(-34816),(-43008),(-53248),(-65536),(-73728),(-79872),(-90112),(-96256),(-108544),(-118784),(-68096)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032)]) (.straight 1 5632 #[0,(-19712),(-39424),(-59136),(-78848)]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 axisTuples0.2.2.1 axisTuples0.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples1.1.2.1 axisTuples1.1.2.2 (.tiny #[0,22820,31012,53833,62025,70217,93037,101229,124050,132242,140435,163255,171447,194267,202459]) (.tiny #[0,(-20480),(-39863),(-59246),(-78629),(-99109),(-118492),(-137874),(-157257),(-177737),(-197120),(-216503),(-234789),(-173422),(-155721)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 0 #[0,(-1130130),(-1190546),(-4096)]) (.straight 1 0 #[0,(-1338002),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples1.2.2.1 axisTuples1.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples2.1.1.1 axisTuples2.1.1.2 (.straight 1 0 #[0,110592,110592,110592]) (.straight 1 0 #[0,0,0,0]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart0645f2e60e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4773abe162
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,13,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,9,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def axisTuples0:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner2,false,(Array.replicate 22 #[(-42),(-30),(-18),(-6),6,18,30,42]),(-154),0,2^60⟩,⟨EasternCensus.owner2,true,(Array.replicate 22 #[(-7),(-5),(-3),(-1),1,3,5,7]),(-154),0,2^60⟩),(⟨EasternCensus.owner4,false,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-83),512,2^60⟩,⟨EasternCensus.owner4,true,(Array.replicate 14 #[35,25,15,5,(-5),(-15),(-25),(-35)]),(-93),532,2^60⟩)),((⟨EasternCensus.owner15,false,(Array.replicate 9 #[6594,4710,2826,942,(-942),(-2826),(-4710),(-6594)]),(-72),(-8478),2^60⟩,⟨EasternCensus.owner15,true,(Array.replicate 9 #[(-7000),(-5000),(-3000),(-1000),1000,3000,5000,7000]),(-70),7000,2^60⟩),(⟨EasternCensus.owner25,false,(Array.replicate 9 #[(-2345),(-1675),(-1005),(-335),335,1005,1675,2345]),(-68),1675,2^60⟩,⟨EasternCensus.owner25,true,(Array.replicate 9 #[2037,1455,873,291,(-291),(-873),(-1455),(-2037)]),(-56),2037,2^60⟩)))
def axisTuples1:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner34,false,#[#[8192,2048,0,(-6144),(-8192),(-14336),(-16384),(-30720)],#[(-8192),(-22528),(-36864),(-38912),(-45056),(-38912),(-53248),(-55296)],#[0,(-2048),(-4096),(-10240),(-20480),(-34816),(-53248),(-67584)]],(-6),(-34816),2^60⟩,⟨EasternCensus.owner34,true,#[#[213666,207522,201378,191138,187042,176802,166562,156322],#[(-194),(-4290),(-14530),22698,10907,(-39106),(-49346),(-59586)],#[(-98088),(-149983),(-152031),(-158175),0,(-182751),(-192991),(-199135)]],(-16),1,2^60⟩),(⟨EasternCensus.owner39,false,(Array.replicate 6 #[(-4172),(-2980),(-1788),(-596),596,1788,2980,4172]),(-45),2728,2^60⟩,⟨EasternCensus.owner39,true,(Array.replicate 6 #[(-385),(-275),(-165),(-55),55,165,275,385]),(-49),1866,2^60⟩)),((⟨EasternCensus.owner46,false,(Array.replicate 4 #[(-33579),(-23985),(-14391),(-4797),4797,14391,23985,33579]),(-40),52066,2^60⟩,⟨EasternCensus.owner46,true,(Array.replicate 4 #[(-18690),(-13350),(-8010),(-2670),2670,8010,13350,18690]),(-28),(-1244),2^60⟩),(⟨EasternCensus.owner50,false,(Array.replicate 6 #[(-1827),(-1305),(-783),(-261),261,783,1305,1827]),(-35),(-552),2^60⟩,⟨EasternCensus.owner50,true,(Array.replicate 6 #[(-903),(-645),(-387),(-129),129,387,645,903]),(-49),2310,2^60⟩)))
def axisTuples2:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner58,false,#[#[(-6094),(-1998),0,7178,(-184),(-4280),(-15167),(-19263)],#[518351,522447,127511,131607,(-57037),(-52941),(-68496),(-79382)],#[94549,90453,79567,79394,79382,81380,85476,81380]],(-26),0,2^60⟩,⟨EasternCensus.owner58,true,#[#[29446,25350,22915,18819,6531,2435,0,(-4096)],#[27011,22915,20480,25823,12288,0,(-2435),196034],#[0,(-2435),(-6531),(-8966),(-13062),(-25350),(-29446),(-33542)]],(-14),22915,2^60⟩),(⟨EasternCensus.owner62,false,(Array.replicate 5 #[(-1827),(-1305),(-783),(-261),261,783,1305,1827]),(-35),2299,2^60⟩,⟨EasternCensus.owner62,true,(Array.replicate 5 #[(-903),(-645),(-387),(-129),129,387,645,903]),(-35),2431,2^60⟩)),((⟨EasternCensus.owner63,false,(Array.replicate 4 #[(-1827),(-1305),(-783),(-261),261,783,1305,1827]),(-28),0,2^60⟩,⟨EasternCensus.owner63,true,(Array.replicate 4 #[(-903),(-645),(-387),(-129),129,387,645,903]),(-28),0,2^60⟩),(⟨EasternCensus.owner67,false,#[#[387936,364861,340285,344614,369190,377382,385574,393766],#[(-268126),(-259934),(-251742),(-227166),(-175640),107904,(-222838),(-247414)]],(-14),125639,2^60⟩,⟨EasternCensus.owner67,true,#[#[(-11293),(-2952),(-13544),(-21736),(-15095),0,8192,13418],#[(-5226),0,15095,23287,29928,21736,13544,19485]],(-14),8192,2^60⟩)))
def axisTuples3:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner68,false,#[#[(-32768),(-8192),0,24576,49152,57344,81920,90112],#[(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192],#[(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192]],(-28),(-16384),2^60⟩,⟨EasternCensus.owner68,true,#[#[0,(-8870),(-32369),(-50572),(-64738),(-82941),(-106440),(-129939)],#[41702,23499,0,(-1819),(-32369),(-55868),(-64738),(-88237)],#[(-29629),(-47833),(-71332),(-7615),(-103701),(-127199),(-136070),(-157889)]],(-14),(-127878),2^60⟩),(⟨EasternCensus.owner70,false,#[#[(-797),0,(-131),1240,1240,1453,1969,2480],#[902233,850247,851044,856896,852071,852283,852800,911456],#[764167,764380,765234,765751,773472,766417,766990,775974]],(-21),1621999,2^60⟩,⟨EasternCensus.owner70,true,#[#[(-1030),(-1030),(-498),(-258),0,(-52),481,721],#[51593,0,240,773,5609,979,1219,53854],#[8163,(-1185),(-979),8290,15641,(-206),0,17034]],(-21),3838,2^60⟩)),((⟨EasternCensus.owner71,false,#[#[(-24576),0,24576,36864,36864,24576,0,(-36864)],#[12288,36864,61440,73728,155159,61440,36864,0]],(-7),50688,2^60⟩,⟨EasternCensus.owner71,true,#[#[(-114097),(-77233),(-52657),(-28081),(-15793),(-15793),0,24576],#[(-259987),(-223123),(-198547),0,(-158177),(-145889),(-145889),(-121313)]],(-21),(-160147),2^60⟩),(⟨EasternCensus.owner72,false,#[#[1830258,1831560,1830946,1832811,1832811,1832811,1833499,1834062],#[25440,0,1302,1865,2553,2553,2553,37166],#[702725,702725,704591,704591,705278,705278,705842,707937]],(-21),2542697,2^60⟩,⟨EasternCensus.owner72,true,#[#[(-803609),(-802871),(-802871),(-802114),(-802114),(-802397),(-801641),(-801641)],#[829824,797506,798263,798263,805603,799001,798737,832085],#[(-948),(-474),(-474),(-474),283,283,0,1394]],(-21),(-1),2^60⟩)))
def axisTuples4:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner74,false,#[#[(-42678),(-18102),13000,37576,37576,13000,0,(-109880)],#[(-55678),(-24576),0,50020,56027,0,(-49152),(-42792)]],(-7),(-15030),2^60⟩,⟨EasternCensus.owner74,true,#[#[(-56480),(-15850),8726,8726,26271,18816,0,(-54912)],#[(-404248),(-394159),(-394159),(-353528),(-246975),(-328952),(-353528),(-342867)]],(-9),(-382361),2^60⟩),(⟨EasternCensus.owner75,false,#[#[(-8071),(-17743),(-7503),(-17743),(-10556),24586,3376,0],#[210649,207273,210965,221205,230277,218152,228392,231914]],(-14),210649,2^60⟩,⟨EasternCensus.owner75,true,#[#[639265,629025,639170,628930,636012,646252,636012,646252],#[(-17227),(-6987),(-17227),(-6987),95,(-10145),0,(-10240)]],(-14),629025,2^60⟩)),((⟨EasternCensus.owner76,false,#[#[(-2816),19712,(-2048),0,0,(-1783),28227,(-1783)],#[961084,886041,908569,906786,906786,908834,887074,909602]],(-14),906786,2^60⟩,⟨EasternCensus.owner76,true,#[#[1066561,1096500,1067041,1069570,1069828,1067780,1097731,1067780],#[52903,(-23266),(-738),(-2786),(-2041),0,(-22047),55164]],(-14),1067041,2^60⟩),(⟨EasternCensus.owner77,false,#[#[792649,748246,728730,708250,715302,728008,747510,799770],#[(-19744),736,20238,32945,39996,19516,0,(-20480)]],(-14),748246,2^60⟩,⟨EasternCensus.owner77,true,#[#[89593,(-14323),0,(-5092),15388,35868,56348,102473],#[(-61440),(-40960),(-20480),0,20480,15388,29711,15125]],(-14),15388,2^60⟩)))
def axisTuples5:(((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices)) × ((AxisPrices × AxisPrices) × (AxisPrices × AxisPrices))):=(((⟨EasternCensus.owner78,false,#[#[11404,0,12288,0,7187,19475,7187,19475],#[(-19475),3457,(-19475),(-7187),1885,(-12288),0,1790]],(-14),0,2^60⟩,⟨EasternCensus.owner78,true,#[#[(-7303),5077,(-7303),(-19591),(-12288),0,(-12288),(-316)],#[(-21102),(-9130),(-21418),(-9130),0,(-14115),(-26403),(-12067)]],(-14),(-21418),2^60⟩),(⟨EasternCensus.owner79,false,#[#[360004,389241,360004,409630,373825,392257,410689,435577],#[(-50685),(-32253),(-13821),64003,0,18432,0,37258]],(-14),378436,2^60⟩,⟨EasternCensus.owner79,true,#[#[(-12024),0,(-18432),(-37012),(-29918),(-11486),6946,(-11486)],#[(-22504),(-40936),(-22504),(-4072),3021,(-15411),(-33991),0]],(-14),(-33991),2^60⟩)),((⟨EasternCensus.owner81,false,#[#[35535,40311,20985,(-12),0,22236,42039,243434],#[(-48475),(-19803),0,22236,22247,1251,(-18075),(-13300)]],(-14),22235,2^60⟩,⟨EasternCensus.owner81,true,#[#[0,(-199047),(-217813),(-239653),(-239545),(-217074),(-197816),2277],#[1222,(-1231),18027,40498,40606,18766,0,3483]],(-14),(-199047),2^60⟩),(⟨EasternCensus.owner82,false,#[#[173335,0,(-30720),(-59908),(-59897),(-29177),1099,24301],#[(-24301),(-1040),29177,59897,59908,30720,0,(-30720)]],(-14),0,2^60⟩,⟨EasternCensus.owner82,true,#[#[1071005,1049912,1020441,989721,990460,1021180,1051143,1073266],#[(-22123),0,29963,60683,61422,30702,1231,(-19862)]],(-14),1051143,2^60⟩)))
def axisTuples6:(AxisPrices × AxisPrices):=(⟨EasternCensus.owner83,false,#[#[114709,98325,77373,60989,44605,0,(-16384),(-37336)],#[16384,0,(-20952),(-37336),(-81941),(-98325),(-114709),(-135661)]],(-14),(-20952),2^60⟩,⟨EasternCensus.owner83,true,#[#[(-198073),(-169657),(-153273),(-104121),(-73571),(-104121),(-75705),(-58684)],#[(-28416),0,16384,0,49152,65536,93952,110336]],(-14),(-87737),2^60⟩)
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank14:Tariff:=.one ⟨#[13,41,55],(-3),(-7)⟩ 27
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def chart : Sheet:=⟨frame,256,#[32768,114699,140303,255028,157334,691455,184727,529073,395871,610352,165512,3118080,156296,2227200,1213192,978216,156837,1213192,1213189,1213195,950461,1213188,1213189,4887552,1213190,609963,1213191,1397608,(-2498),6974464,1213189,1213192,465503,1213190,581455,6773760,32768,1213189,448095,4849664,32768,5152768,32768,1213188,1213188,1213190,32768,7275520,184727,1213192,1213189,1008569,32768,1518094,535651,4963328,1213189,430558,32768,8881152,32768,496074,1213192,1213193],#[0,2838749,1921473,1537067,1537814,1936778,2881170,0,0,0,890644,601876,602621,891388,1537511,0,1914569,891301,358630,131072,131072,359404,892437,1976448,1538489,602159,131072,0,0,131072,603390,1540764,1539681,602171,131072,0,0,131072,603412,1548485,1917706,892484,360640,131078,131336,360970,893725,0,0,1553386,893254,603606,603716,893998,1561569,2959060,0,2863637,1946357,1542283,1549626,1961667,0,0],#[.parity,.parity,(Tariff.axes axisTuples0.1.1.1 axisTuples0.1.1.2),(Tariff.axes axisTuples0.1.2.1 axisTuples0.1.2.2),(Tariff.axes axisTuples0.2.1.1 axisTuples0.2.1.2),(Tariff.axes axisTuples0.2.2.1 axisTuples0.2.2.2),(Tariff.axes axisTuples1.1.1.1 axisTuples1.1.1.2),(Tariff.axes axisTuples1.1.2.1 axisTuples1.1.2.2),(Tariff.axes axisTuples1.2.1.1 axisTuples1.2.1.2),(Tariff.axes axisTuples1.2.2.1 axisTuples1.2.2.2),(Tariff.axes axisTuples2.1.1.1 axisTuples2.1.1.2),(Tariff.axes axisTuples2.1.2.1 axisTuples2.1.2.2),bank12,(Tariff.axes axisTuples2.2.1.1 axisTuples2.2.1.2),bank14,(Tariff.axes axisTuples2.2.2.1 axisTuples2.2.2.2),(Tariff.axes axisTuples3.1.1.1 axisTuples3.1.1.2),(Tariff.axes axisTuples3.1.2.1 axisTuples3.1.2.2),(Tariff.axes axisTuples3.2.1.1 axisTuples3.2.1.2),(Tariff.axes axisTuples3.2.2.1 axisTuples3.2.2.2),bank20,(Tariff.axes axisTuples4.1.1.1 axisTuples4.1.1.2),(Tariff.axes axisTuples4.1.2.1 axisTuples4.1.2.2),(Tariff.axes axisTuples4.2.1.1 axisTuples4.2.1.2),bank24,(Tariff.axes axisTuples4.2.2.1 axisTuples4.2.2.2),(Tariff.axes axisTuples5.1.1.1 axisTuples5.1.1.2),(Tariff.axes axisTuples5.1.2.1 axisTuples5.1.2.2),bank28,(Tariff.axes axisTuples5.2.1.1 axisTuples5.2.1.2),bank30,(Tariff.axes axisTuples5.2.2.1 axisTuples5.2.2.2),(Tariff.axes axisTuples6.1 axisTuples6.2)],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[5,7],#[],#[],#[2,19],#[3,13],#[],#[],#[],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069397807095,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18158513697557839871,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,17870283317094383615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446742974197923839,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4539206211924360318
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,12⟩,⟨1,1,2⟩),(3,⟨1,1,0⟩,⟨1,1,(-10)⟩),(4,⟨1,1,(-1884)⟩,⟨1,1,2000⟩),(5,⟨1,1,670⟩,⟨1,1,(-582)⟩),(7,⟨1,1,1192⟩,⟨1,1,110⟩),(8,⟨1,1,9594⟩,⟨1,1,5340⟩),(9,⟨1,1,522⟩,⟨1,1,258⟩),(11,⟨1,1,522⟩,⟨1,1,258⟩),(13,⟨1,1,522⟩,⟨1,1,258⟩)]
theorem extraOK:∀i s:Cell,(i=19 → s≠58) → (i=44 → s≠40) → (i=34 → s≠24 ∧ s≠32 ∧ s≠59) → (i=9 → s≠3 ∧ s≠24 ∧ s≠32) → chart.extra i s=true:=by
 have blocked19:∀s:Cell,s≠58 → chart.extra 19 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠40 → chart.extra 44 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠24 ∧ s≠32 ∧ s≠59 → chart.extra 34 s=true:=by decide +kernel
 have blocked9:∀s:Cell,s≠3 ∧ s≠24 ∧ s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠19 → i≠44 → i≠34 → i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h19 h44 h34 h9
 by_cases eq19:i=19
 · subst i; exact blocked19 s (h19 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq19 eq44 eq34 eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m199,m199,m199,m199,m199,m199,m199,m199,m199,m169,m199,m2,m199,m117,m199,m199,m199,m199,m199,m149,m199,m199,m199,m4,m199,m199,m199,m199,m199,m5,m199,m199,m199,m199,m198,m7,m199,m199,m199,m89,m199,m87,m199,m199,m157,m199,m199,m10,m199,m199,m199,m199,m199,m199,m199,m9,m199,m199,m199,m12,m199,m199,m199,m199]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 axisTuples0.1.1.1 axisTuples0.1.1.2 (.straight 1 12 #[0,(-42),(-84),(-126),(-168),(-210),(-252),(-294),(-336),(-378),(-420),(-462),(-504),(-546),(-588),(-630),(-672),(-714),(-756),(-798),(-840),(-882),(-924)]) (.straight 1 2 #[0,(-7),(-14),(-21),(-28),(-35),(-42),(-49),(-56),(-63),(-70),(-77),(-84),(-91),(-98),(-105),(-112),(-119),(-126),(-133),(-140),(-147),(-154)]) rfl rfl rfl EasternCensus.covers2,
PrefixBooks.axes 3 axisTuples0.1.2.1 axisTuples0.1.2.2 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (.straight 1 (-10) #[0,35,70,105,140,175,210,245,280,315,350,385,420,455,490]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 axisTuples0.2.1.1 axisTuples0.2.1.2 (.straight 1 (-1884) #[0,6594,13188,19782,26376,32970,39564,46158,52752,59346]) (.straight 1 2000 #[0,(-7000),(-14000),(-21000),(-28000),(-35000),(-42000),(-49000),(-56000),(-63000)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 axisTuples0.2.2.1 axisTuples0.2.2.2 (.straight 1 670 #[0,(-2345),(-4690),(-7035),(-9380),(-11725),(-14070),(-16415),(-18760),(-21105)]) (.straight 1 (-582) #[0,2037,4074,6111,8148,10185,12222,14259,16296,18333]) rfl rfl rfl EasternCensus.covers25,
PrefixBooks.axes 6 axisTuples1.1.1.1 axisTuples1.1.1.2 (.tiny #[0,(-14336),(-28672),(-34816),(-36864),(-43008),(-45056),(-51200),(-53248),(-67584),(-69632),(-75776),(-69632),(-83968),(-86016)]) (.tiny #[213472,207328,199136,190944,186848,174560,164320,154080,147936,141792,131552,127456,117216,106976,96736]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 axisTuples1.1.2.1 axisTuples1.1.2.2 (.straight 1 1192 #[0,(-4172),(-8344),(-12516),(-16688),(-20860),(-25032)]) (.straight 1 110 #[0,(-385),(-770),(-1155),(-1540),(-1925),(-2310)]) rfl rfl rfl EasternCensus.covers39,
PrefixBooks.axes 8 axisTuples1.2.1.1 axisTuples1.2.1.2 (.straight 1 9594 #[0,(-33579),(-67158),(-100737),(-134316)]) (.straight 1 5340 #[0,(-18690),(-37380),(-56070),(-74760)]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 axisTuples1.2.2.1 axisTuples1.2.2.2 (.straight 1 522 #[0,(-1827),(-3654),(-5481),(-7308),(-9135),(-10962)]) (.straight 1 258 #[0,(-903),(-1806),(-2709),(-3612),(-4515),(-5418)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 axisTuples2.1.1.1 axisTuples2.1.1.2 (.tiny #[512257,516353,121417,125513,(-63131),(-59035),(-74590),(-85476),(-81380),(-79382),(-72204),(-79566),(-83663),(-94549),(-98645)]) (.tiny #[56457,52361,48265,45830,33542,29446,25350,22915,18819,6531,2435,0,(-4096),(-6531),191938]) rfl rfl rfl EasternCensus.covers58,
PrefixBooks.axes 11 axisTuples2.1.2.1 axisTuples2.1.2.2 (.straight 1 522 #[0,(-1827),(-3654),(-5481),(-7308),(-9135)]) (.straight 1 258 #[0,(-903),(-1806),(-2709),(-3612),(-4515)]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 axisTuples2.2.1.1 axisTuples2.2.1.2 (.straight 1 522 #[0,(-1827),(-3654),(-5481),(-7308)]) (.straight 1 258 #[0,(-903),(-1806),(-2709),(-3612)]) rfl rfl rfl EasternCensus.covers63,
BoundBooks.ordinary 14 bank14,
PrefixBooks.axes 15 axisTuples2.2.2.1 axisTuples2.2.2.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 axisTuples3.1.1.1 axisTuples3.1.1.2 (.tiny #[(-147456),(-122880),(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192,32768,57344,65536,90112,98304]) (.tiny #[41702,23499,0,(-8870),(-32369),(-55868),(-64738),(-88237),(-106440),(-129939),(-138809),(-162308),(-185807),(-194677),(-218176)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 axisTuples3.1.2.1 axisTuples3.1.2.2 (.tiny #[901436,849450,850247,850116,850913,851486,851700,852152,852669,853523,853736,854252,854763,855280,913936]) (.tiny #[50563,(-1030),(-1030),(-790),(-258),(-51),(-52),188,721,961,927,1167,1700,1940,54575]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 axisTuples3.2.1.1 axisTuples3.2.1.2 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 axisTuples3.2.2.1 axisTuples3.2.2.2 (.tiny #[1855698,1830258,1831560,1830946,1832248,1832811,1832811,1833499,1833499,1835364,1835364,1835364,1836052,1836615,1871228]) (.tiny #[26215,(-6103),(-5365),(-5365),(-4608),(-4608),(-4891),(-4135),(-4135),(-3378),(-3396),(-3660),(-2904),(-2904),30444]) rfl rfl rfl EasternCensus.covers72,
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
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart4773abe162
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart9d374111e9
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart9d374111e9.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart9d374111e9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart9d374111e9
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=24) (h10:q 9=3) (h45:q 44=57) (omit20:q 19≠58) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
end OriginalBoard8.Tariffs.ActualChart9d374111e9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94a5ca4335
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137602+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart94a5ca4335.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137602+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart94a5ca4335
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94a5ca4335
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=24) (h10:q 9=3) (omit20:q 19≠58) (omit45:q 44≠40 ∧ q 44≠57) : original q≤550408:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137602 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart94a5ca4335
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137609+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartbb9a9fa6ca.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137609+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=24) (h10:q 9=32) (omit20:q 19≠58) (omit45:q 44≠40) : original q≤550436:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137609 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartbb9a9fa6ca
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7f71e82605
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137610+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart7f71e82605.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137610+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart7f71e82605
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7f71e82605
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=24) (omit20:q 19≠58) (omit45:q 44≠40) (omit10:q 9≠3 ∧ q 9≠32) : original q≤550440:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137610 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart7f71e82605
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta82cc52c6d
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualCharta82cc52c6d.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137611+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualCharta82cc52c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualCharta82cc52c6d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h10:q 9=32) (omit20:q 19≠58) (omit45:q 44≠40) (omit35:q 34≠24) : original q≤550444:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137611 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualCharta82cc52c6d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartb52a6ec4e7.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=59) (h45:q 44=57) (omit20:q 19≠58) (omit10:q 9≠32) : original q≤550464:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137616 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartb52a6ec4e7
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2d2099ef5b
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart2d2099ef5b.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137606+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart2d2099ef5b
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart2d2099ef5b
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=59) (omit20:q 19≠58) (omit45:q 44≠40 ∧ q 44≠57) (omit10:q 9≠32) : original q≤550424:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137606 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart2d2099ef5b
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc67e63b275
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartc67e63b275.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartc67e63b275
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartc67e63b275
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=32) (h10:q 9=3) (h45:q 44=57) (omit20:q 19≠58) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
end OriginalBoard8.Tariffs.ActualChartc67e63b275
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6956f9abc6
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart6956f9abc6.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137604+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart6956f9abc6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6956f9abc6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=32) (h10:q 9=3) (omit20:q 19≠58) (omit45:q 44≠40 ∧ q 44≠57) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart6956f9abc6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb0f0382d6
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137595+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChartbb0f0382d6.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137595+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartbb0f0382d6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbb0f0382d6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=32) (h45:q 44=57) (h10:q 9=24) (omit20:q 19≠58) : original q≤550380:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,34,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
 exact actualBothBound chart freeChairs actualChairs 137595 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartbb0f0382d6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart25737fa039
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137608+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart25737fa039.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137608+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart25737fa039
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart25737fa039
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=32) (h45:q 44=57) (omit20:q 19≠58) (omit10:q 9≠3 ∧ q 9≠24 ∧ q 9≠32) : original q≤550432:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137608 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart25737fa039
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137601+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart9cb7dd95f6.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137601+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h35:q 34=32) (omit20:q 19≠58) (omit45:q 44≠40 ∧ q 44≠57) (omit10:q 9≠3 ∧ q 9≠32) : original q≤550404:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,13,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h14
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137601 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart9cb7dd95f6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart649b26b815
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137616+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart649b26b815.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137616+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart649b26b815
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart649b26b815
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h10:q 9=3) (h45:q 44=57) (omit20:q 19≠58) (omit35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
end OriginalBoard8.Tariffs.ActualChart649b26b815
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94959c41ff
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart94959c41ff.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137607+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart94959c41ff
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart94959c41ff
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h10:q 9=3) (omit20:q 19≠58) (omit45:q 44≠40 ∧ q 44≠57) (omit35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) : original q≤550428:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137607 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart94959c41ff
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0645f2e60e
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137607+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart0645f2e60e.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137607+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart0645f2e60e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart0645f2e60e
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (h10:q 9=24) (omit20:q 19≠58) (omit45:q 44≠40) (omit35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) : original q≤550428:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,13,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137607 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart0645f2e60e
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4773abe162
open Finset Invoices ActualAxisWheels
theorem actualSmallFacts : (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) := by
 exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem actualPhysicalPages(j:Fin 8):BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true:=by
 apply ChairTemplates.full
 fin_cases j <;> decide +kernel
theorem originalRegionalLedger : ActualChart4773abe162.allMeasuredOriginalSalaryAndDivisorFacts :=
 ⟨actualSmallFacts.1,actualSmallFacts.2.1,actualSmallFacts.2.2,smallerActualSeatCertificate,actualPhysicalPages⟩

theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137611+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4773abe162
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4773abe162
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=62) (h14:q 13=9) (h40:q 39=15) (h56:q 55=8) (omit20:q 19≠58) (omit45:q 44≠40) (omit35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) (omit10:q 9≠3 ∧ q 9≠24 ∧ q 9≠32) : original q≤550444:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit20) (fun hi=>by subst i; exact omit45) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137611 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart4773abe162
end OriginalDelacorteEightLiteral24At48
end

section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
private theorem pricedBranch2aabbaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (p10:q 9=3) (p45:q 44=57) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChart9d374111e9.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbaab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40 ∧ q 44≠57):original q≤550468:=by
 exact le_trans (ActualChart94a5ca4335.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40):original q≤550468:=by
 by_cases e:q 44=57
 · exact pricedBranch2aabbaaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbaab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabbaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (p10:q 9=32) (o20:q 19≠58) (o45:q 44≠40):original q≤550468:=by
 exact le_trans (ActualChartbb9a9fa6ca.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (o20:q 19≠58) (o45:q 44≠40) (o10:q 9≠3 ∧ q 9≠32):original q≤550468:=by
 exact le_trans (ActualChart7f71e82605.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (o20:q 19≠58) (o45:q 44≠40) (o10:q 9≠3):original q≤550468:=by
 by_cases e:q 9=32
 · exact pricedBranch2aabbaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=24) (o20:q 19≠58) (o45:q 44≠40):original q≤550468:=by
 by_cases e:q 9=3
 · exact pricedBranch2aabbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aabbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p10:q 9=32) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24):original q≤550468:=by
 exact le_trans (ActualCharta82cc52c6d.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=59) (p45:q 44=57) (o20:q 19≠58) (o10:q 9≠32):original q≤550468:=by
 exact le_trans (ActualChartb52a6ec4e7.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=59) (o20:q 19≠58) (o45:q 44≠40 ∧ q 44≠57) (o10:q 9≠32):original q≤550468:=by
 exact le_trans (ActualChart2d2099ef5b.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)) (by decide)
private theorem pricedBranch2aabbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=59) (o20:q 19≠58) (o45:q 44≠40) (o10:q 9≠32):original q≤550468:=by
 by_cases e:q 44=57
 · exact pricedBranch2aabbbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch2aabbbbbaaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p10:q 9=3) (p45:q 44=57) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChartc67e63b275.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbbbbaab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40 ∧ q 44≠57):original q≤550468:=by
 exact le_trans (ActualChart6956f9abc6.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40):original q≤550468:=by
 by_cases e:q 44=57
 · exact pricedBranch2aabbbbbaaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbbaab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabbbbbabaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p45:q 44=57) (p10:q 9=24) (o20:q 19≠58):original q≤550468:=by
 exact le_trans (ActualChartbb0f0382d6.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (by decide)
private theorem pricedBranch2aabbbbbabab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p45:q 44=57) (o20:q 19≠58) (o10:q 9≠3 ∧ q 9≠24 ∧ q 9≠32):original q≤550468:=by
 exact le_trans (ActualChart25737fa039.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (p45:q 44=57) (o20:q 19≠58) (o10:q 9≠3 ∧ q 9≠32):original q≤550468:=by
 by_cases e:q 9=24
 · exact pricedBranch2aabbbbbabaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbbabab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabbbbbabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (o20:q 19≠58) (o45:q 44≠40 ∧ q 44≠57) (o10:q 9≠3 ∧ q 9≠32):original q≤550468:=by
 exact le_trans (ActualChart9cb7dd95f6.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (o20:q 19≠58) (o45:q 44≠40) (o10:q 9≠3 ∧ q 9≠32):original q≤550468:=by
 by_cases e:q 44=57
 · exact pricedBranch2aabbbbbaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch2aabbbbbabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch2aabbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p35:q 34=32) (o20:q 19≠58) (o45:q 44≠40) (o10:q 9≠32):original q≤550468:=by
 by_cases e:q 9=3
 · exact pricedBranch2aabbbbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
private theorem pricedBranch2aabbbbbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p10:q 9=3) (p45:q 44=57) (o20:q 19≠58) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59):original q≤550468:=by
 exact le_trans (ActualChart649b26b815.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40 ∧ q 44≠57) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59):original q≤550468:=by
 exact le_trans (ActualChart94959c41ff.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p10:q 9=3) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59):original q≤550468:=by
 by_cases e:q 44=57
 · exact pricedBranch2aabbbbbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch2aabbbbbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch2aabbbbbbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (p10:q 9=24) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59):original q≤550468:=by
 exact le_trans (ActualChart0645f2e60e.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) (o10:q 9≠3 ∧ q 9≠24 ∧ q 9≠32):original q≤550468:=by
 exact le_trans (ActualChart4773abe162.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)) (by decide)
private theorem pricedBranch2aabbbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) (o10:q 9≠3 ∧ q 9≠32):original q≤550468:=by
 by_cases e:q 9=24
 · exact pricedBranch2aabbbbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch2aabbbbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch2aabbbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠32 ∧ q 34≠59) (o10:q 9≠32):original q≤550468:=by
 by_cases e:q 9=3
 · exact pricedBranch2aabbbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch2aabbbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch2aabbbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24 ∧ q 34≠59) (o10:q 9≠32):original q≤550468:=by
 by_cases e:q 34=32
 · exact pricedBranch2aabbbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch2aabbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24) (o10:q 9≠32):original q≤550468:=by
 by_cases e:q 34=59
 · exact pricedBranch2aabbbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch2aabbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40) (o35:q 34≠24):original q≤550468:=by
 by_cases e:q 9=32
 · exact pricedBranch2aabbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private theorem pricedBranch2aabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62) (p14:q 13=9) (p40:q 39=15) (p56:q 55=8) (o20:q 19≠58) (o45:q 44≠40):original q≤550468:=by
 by_cases e:q 34=24
 · exact pricedBranch2aabba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 · exact pricedBranch2aabbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem printedTwentyOffTheEndInTheEasternSeatSixtyTwoRoom(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=62)(p14:q 13=9)(p40:q 39=15)(p56:q 55=8)(p20:q 19≠58)(p45:q 44≠40):original q≤550468:=pricedBranch2aabb q p60 p30 p48 p36 p24 p12 p42 p14 p40 p56 p20 p45
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.printedTwentyOffTheEndInTheEasternSeatSixtyTwoRoom
