import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
/- Credit: @damred with OpenAI. Original 9 × 9 Delacorte board and unrestricted unmarked labels; one registered far corner geometry obligation. -/
section
namespace FourPhysicalOriginalFarEdgeBills
open Finset
def rimAndExceptionalShape : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({1,7,9,17,63,71,73,79,80}:Finset (Fin 81)) → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∉({63,73}:Finset (Fin 81)) ∧ (w 47=1 → w 35=73 ∧ w 39=17)
def lastTwicePinned : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ w 29=80
def exceptionalScore : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=80 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def tandem : Prop:=∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35∈({63,73}:Finset (Fin 81)) → w 39∈({7,17}:Finset (Fin 81)) → w 47∈({7,17}:Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def target : Prop:=∀ q:Fin 81 ≃ Fin 9 × Fin 9, q 59=(0,0) → q 71=(0,8) → q 79=(8,0) →
   q 35∈({(7,0),(8,1)}:Finset (Fin 9 × Fin 9)) →
   q 39∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) → q 47∈({(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,1),(8,7),(8,8)} : Finset (Fin 9 × Fin 9)) →
   298864 < OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → let w:=q.trans finProdFinEquiv
   w 39∈({7,17}:Finset (Fin 81)) ∧ w 47∈({9,71,79,80}:Finset (Fin 81))
end FourPhysicalOriginalFarEdgeBills
end

section
namespace RealPrintedTwentyAndThirtyRemainingFarGrid
open Finset
def H1 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → 298864<OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19∈({62,70}:Finset (Fin 81)) ∧ (w 19=62 → w 29∈({71,79,80}:Finset (Fin 81)))
def H2 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=70 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H3 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=71 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
def H4 : Prop :=
 ∀q:Fin 81 ≃ Fin 9 × Fin 9,q 59=(0,0) → q 71=(0,8) → q 79=(8,0) → let w:=q.trans finProdFinEquiv
 w 35=73 → w 39=17 → w 47=1 → w 19=62 → w 29=79 → OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1)≤298864
end RealPrintedTwentyAndThirtyRemainingFarGrid
end

section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual
open Finset
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
def y (s : Cell) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 40, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 40, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 40, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 40, w d i (q i)) =
    ∑ d ∈ Icc 1 40, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/-- All 81 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
theorem wholeOriginalBoardCeiling (q : Board) (scale : ℤ) (w : Wage)
    (allowed : Cell → Cell → Prop) (held : ∀ i, allowed i (q i))
    (rows cols : Cell → ℤ) (lo : ℕ → ℤ)
    (priceCheck : ∀ i s, allowed i s → prize scale w i s ≤ rows i + cols s)
    (billCheck : ∀ d ∈ Icc 1 40, lo d ≤ bank scale w q d) :
    scale * original q ≤ ((∑ i, rows i) + ∑ s, cols s) - ∑ d ∈ Icc 1 40, lo d := by
  rw [exactPayroll]
  have rp := Finset.sum_le_sum (s := (univ : Finset Cell)) (fun i _ => priceCheck i (q i) (held i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp q cols] at rp
  exact sub_le_sub rp (Finset.sum_le_sum billCheck)

/-- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
theorem upperFromScaledPhysicalGrid (q : Board) (scale cap score : ℤ)
    (positive : 0 < scale) (four : original q = 4 * score)
    (paid : scale * original q ≤ cap) (bound : cap < scale * 1195460) :
    original q ≤ 1195456 := by
  have sm : original q < 1195460 := by
    by_contra hn
    have v : 0 ≤ original q - 1195460 := by omega
    nlinarith only [mul_nonneg (le_of_lt positive) v, paid, bound]
  omega

end RealNineGridDual
end

section
namespace RealPhysicalNineAxis
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (8*j+1)).all fun z =>
   (List.range 9).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (8*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/-- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 9) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 8*j := by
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
end RealPhysicalNineAxis
end

section
namespace RealNineGridDual.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 9 :=
 if a then ⟨s.val % 9, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 9, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-8 := by cases a <;> rfl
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
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalNineAxis.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalNineAxis.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalNineAxis.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalNineAxis.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-8*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/-- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
theorem oneAxis (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows pot : RealPhysicalNineAxis.Table) (rate shift floor : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.paid n rate shift floor rows pot=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.valid n rate shift floor rows pot check cs
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealPhysicalNineAxis.SelfPaid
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
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 9) : ℤ :=
 if c.val≤z ∧ z-c.val≤8*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (8*(j+1)+1) =>
   ((List.finRange 9).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤8*j) (c : Fin 9) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<8*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 9).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (8*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 9)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤8*j := by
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
end RealPhysicalNineAxis.SelfPaid
end
end

section
section
namespace RealNineGridDual.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalNineAxis.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-8*(n:ℤ)=shift)
    (check : RealPhysicalNineAxis.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 9 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalNineAxis.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalNineAxis.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalNineAxis.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalNineAxis.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalNineAxis.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.StaticAssignments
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
end RealNineGridDual.StaticAssignments
end

section
namespace RealNineGridDual.ReifiedOriginal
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
 rows : RealPhysicalNineAxis.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalNineAxis.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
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
end RealNineGridDual.ReifiedOriginal
end
end

section
section
namespace RealNineGridDual
open Finset
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end RealNineGridDual
end

section
namespace RealNineGridDual.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 81).all fun t =>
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
end RealNineGridDual.SharedBank
end

section
namespace RealNineGridDual.ReifiedOriginal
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
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.SharedBank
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
end RealNineGridDual.SharedBank
end
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
section
section
namespace RealNineGridDual.ReifiedOriginal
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
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual
open Finset
end RealNineGridDual
end

section
namespace RealNineGridDual.ReifiedOriginal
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
 | .parity => 0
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
    have h:0≤rate*physicalSquare d q:=mul_nonneg nonneg (by unfold physicalSquare; positivity)
    simpa [Tariff.floor,Tariff.wage] using h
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
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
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
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 41,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 40).filter (fun d=>(c.purse d).pays i=true)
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
end RealNineGridDual.ReifiedOriginal
end
end

section
section
open scoped BigOperators
open Finset
namespace OriginalNineGridArithmetic
abbrev Cell := Fin 81
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 9 : ℕ)
def row (s : Cell) : ℤ := (s.val / 9 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 81) : ℤ := 2 * ((s.val / 9 : ℕ) : ℤ) - 8
  let y (s : Fin 81) : ℤ := 2 * ((s.val % 9 : ℕ) : ℤ) - 8
  let labels (d : ℕ) : Finset (Fin 81) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 81, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 8) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 8)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*8 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 8)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 32 * (∑ i ∈ s,f i) + (s.card : ℤ)*64 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 32*f i + 64) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-8)^2)-(∑i ∈ s,(2*f i-8))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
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
  ∑ d ∈ Icc 1 40, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-8)^2+(2*column (q i)-8)^2)) -
       (∑ d ∈ Icc 1 40, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-8))^2+(∑ i ∈ labels d,(2*column (q i)-8))^2)) = _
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
theorem strictHighReallyPaysNextWholeScore (q : Board) (h : 1195456 < registered q) :
    1195460 ≤ registered q := by rw [genuineCenteredValueIsFourTimesAnInteger] at h ⊢; omega
end OriginalNineGridArithmetic
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^81-1)).testBit s.val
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
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
theorem Sheet.genuineCap (c:Sheet) (q:Board) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true) :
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
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 40, (c.purse d).accept c.frame d (c.rate d)=true)
 (h:c.total<c.scale*(4*(goal+1))) : original q≤4*goal := by
 have b:=c.genuineCap q pos held perm menu rows bills
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b h)
 have four : original q=4*OriginalNineGridArithmetic.original q := OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal
end

section
namespace RealNineGridDual.ReifiedOriginal
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 81).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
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
end RealNineGridDual.ReifiedOriginal
end
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def tile (j k:Fin 9):Cell:=⟨9*j.val+k.val,by omega⟩
def divisor (j:Fin 10)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidOwnerPage (c:Sheet)(m:Nat)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>c.simpleRow m (tile j k)
def paidDivisorPage (c:Sheet)(m:Nat)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d)
def allPayments (c:Sheet)(m:Nat):Prop:=
 (∀j:Fin 9,paidOwnerPage c m j=true) ∧ (∀j:Fin 10,paidDivisorPage c m j=true)
theorem everyRelevantBill (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (d:Nat)(hd:d∈Icc 1 40):
 (c.purse d).accept c.frame d (c.rate d)=true:=by
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let j:Fin 10:=⟨(d-1)/4,by omega⟩
 let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
 have bills:=all.2 j
 have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
 have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
 dsimp only at fine
 rw [eq] at fine
 rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
theorem everyRelevantRow (c:Sheet)(m:Nat)(seats:c.frame.matches m)
 (all:allPayments c m) (i:Cell):c.rowOK i=true:=by
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have rows:=all.1 j
 have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
 have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
 exact c.trueRow _ seats _ (eq ▸ fine)
theorem genuineBillForOneDivisor (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q) (seats:c.frame.matches m)(all:allPayments c m)
 (d:Nat)(hd:d∈Icc 1 40):c.low d≤bank c.scale c.pay q d:=by
 have interval:=Finset.mem_Icc.mp hd
 have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
 have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
 have nonneg : 0≤c.rate d:=by rw [rate];positivity
 have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held
   (everyRelevantBill c m seats all d hd)
 change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
 rw [←mul_assoc,←rate]
 exact p
theorem singleChairToll (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell):
 c.scale*original q + (c.row i+c.col (q i)-c.salary i (q i))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
  (f:=fun j:Cell=>c.row j+c.col (q j)-c.salary j (q j))
  (fun j _=>positive j) (Finset.mem_univ i)
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col] at one
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
theorem originalBound (c:Sheet)(m:Nat)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 exact c.originalBound q goal pos p h men (everyRelevantRow c m seats all) (everyRelevantBill c m seats all) low
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
theorem trueUnpaidLabel (p:Donors)(f:Frame)(d:ℕ)(i:Cell)(good:p.truth f d)(listed:p.slot i<p.unpinned.size):i∈labels d:=by
 obtain ⟨cover,_,_,_,_,idx⟩:=good
 rw [cover]
 apply Finset.mem_union_left
 exact Finset.mem_image.mpr ⟨p.slot i,Finset.mem_range.mpr listed,((idx i ⟨_,listed⟩).2 rfl).symm⟩
theorem payerMustBeDivisorMultiple (t:Tariff)(f:Frame)(d:ℕ)(r:ℤ)(i:Cell)
 (valid:t.accept f d r=true)(paid:t.pays i=true):d∣i.val+1:=by
 suffices i∈labels d by exact (Finset.mem_filter.mp this).2
 cases t with
 | parity=>simp [Tariff.pays] at paid
 | frozen z=>simp [Tariff.pays] at paid
 | one p a=>
   obtain ⟨_,cover,_⟩:=of_decide_eq_true valid
   have e:i=a:=by simpa [Tariff.pays] using paid
   subst i
   rw [cover]
   exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
 | two p=>
   have h:p.truth f d ∧ p.numerics f r:=of_decide_eq_true valid
   rw [h.1.1]
   have e:i=p.a ∨ i=p.b:=by simpa [Tariff.pays] using paid
   rcases e with e|e
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by decide,rfl⟩)
   · subst i;exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1,by decide,rfl⟩)
 | axes x y=>
   obtain ⟨_,_,xt,_,yt,_⟩:=of_decide_eq_true valid
   have e:x.p.slot i<x.p.unpinned.size ∨ y.p.slot i<y.p.unpinned.size:=of_decide_eq_true paid
   rcases e with e|e
   · exact trueUnpaidLabel x.p f d i xt e
   · exact trueUnpaidLabel y.p f d i yt e
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def naturalDivisors: Array (Array ℕ):=((List.finRange 81).map fun i=>
 (((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))).toArray).toArray
theorem trueUniversalMenu:∀i:Cell, (naturalDivisors[i.val]?.getD #[]).toList.toFinset =
 (Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem salaryFromUniversalMenu (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors)
 (valid:∀d∈Icc 1 40,(c.purse d).accept c.frame d (c.rate d)=true):prize c.scale c.pay i s=c.salary i s:=by
 have M:c.contributors i=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by unfold Sheet.contributors;rw [menu];exact trueUniversalMenu i
 unfold prize Sheet.salary moment
 rw [trueMass,M,←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd unpaid
 apply (c.purse d).nothingFromOtherTiles
 by_cases pays:(c.purse d).pays i=true
 · exact (unpaid (Finset.mem_filter.mpr ⟨hd,payerMustBeDivisorMultiple _ _ _ _ _ (valid d hd) pays⟩)).elim
 · cases h:(c.purse d).pays i <;> simp_all
theorem physicalBoundFromOneTrueMenu (c:Sheet)(m:ℕ)(goal:ℤ)(all:allPayments c m)
 (seats:c.frame.matches m)(men:c.menu=naturalDivisors)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*goal:=by
 have b:c.scale*original q≤c.total:=by
  apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q p h) c.row c.col c.low
  · intro i s ha
    rw [salaryFromUniversalMenu c i s men (everyRelevantBill c m seats all)]
    exact of_decide_eq_true (everyRelevantRow c m seats all i) s ha
  · exact genuineBillForOneDivisor c q m pos p seats all
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b low)
 have four:original q=4*OriginalNineGridArithmetic.original q:=OriginalNineGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
def gap (c:Sheet)(i s:Cell):ℤ:=c.row i+c.col s-c.salary i s
/-- Each reference placement is a true bijection. A potential may be chosen anew for
the seat being tested; its global charges then cancel between two permutations. -/
theorem oneExactAlternativeAssignment (c:Sheet)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (eligible:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    gap c i (q i)+v (p i)-v (q i) ≤ (∑j,c.row j)+(∑s,c.col s)-∑j,c.salary j (q j) := by
  have one:=Finset.single_le_sum (s:=(Finset.univ:Finset Cell))
    (f:=fun j=>gap c j (q j)+v (p j)-v (q j))
    (fun j _=>eligible j) (Finset.mem_univ i)
  simpa only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_sub_cancel_right] using one
/-- Any individually derived excess in the physical divisor bills can be combined with
the alternate assignment price. No interpolated layouts, optimizer or integrality relaxation. -/
theorem actualAssignmentAndAllPhysicalDonorCharges (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j))
    (surcharge:ℕ→ℤ)
    (paid:∀d∈Icc 1 40,c.low d+surcharge d≤bank c.scale c.pay q d) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) + ∑d∈Icc 1 40,surcharge d ≤ c.total := by
  have cell:=oneExactAlternativeAssignment c p q v i legal
  have join : (∑ j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
    Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
  have bills:=Finset.sum_le_sum (s:=Icc 1 40) paid
  rw [Finset.sum_add_distrib] at bills
  rw [exactPayroll,join]
  change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  omega
theorem physicalSingleSeatWithPotential (c:Sheet)(m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
    (pos:0<c.scale)(frame:c.frame.holds q)(seats:c.frame.matches m)
    (all:allPayments c m)(menu:decide c.exactMenu=true)
    (legal:∀j,0≤gap c j (q j)+v (p j)-v (q j)) :
    c.scale*original q + (gap c i (q i)+v (p i)-v (q i)) ≤ c.total := by
  have h:=actualAssignmentAndAllPhysicalDonorCharges c m p q v i menu legal (fun _=>0)
     (fun d hd=>by simpa using genuineBillForOneDivisor c q m pos frame seats all d hd)
  simpa using h
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem sumOfPaidRowGapsAndActualDivisor (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>c.trueSalary i _ menu
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneRepricedPhysicalBank (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisor c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset
theorem simultaneousPhysicalSeatTollsWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>salaryFromUniversalMenu c j (q j) menu (everyRelevantBill c m seats all)
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega

theorem oneOriginalPaidOwnerAllowsOnlyARegionWithNaturalDivisors (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTollsWithNaturalDivisors c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega

theorem sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors (c:Sheet)(q:Board)(m:ℕ)
    (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
    (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
    (T:Finset Cell)(d:ℕ)(hd:d∈Icc 1 40) :
    c.scale*original q + (∑i∈T,gap c i (q i)) + (bank c.scale c.pay q d-c.low d) ≤ c.total := by
  have hg (i:Cell):0≤gap c i (q i) := sub_nonneg.mpr (of_decide_eq_true
    (everyRelevantRow c m seats all i) (q i) (c.permitted q held per i))
  have sub : (∑i∈T,gap c i (q i)) ≤ ∑i,gap c i (q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>hg i)
  have ex:=Finset.single_le_sum (s:=Icc 1 40) (f:=fun a=>bank c.scale c.pay q a-c.low a)
    (fun a ha=>sub_nonneg.mpr (genuineBillForOneDivisor c q m pos held seats all a ha)) hd
  have wage:(∑i,prize c.scale c.pay i (q i))=∑i,c.salary i (q i):=
    Finset.sum_congr rfl fun i _=>salaryFromUniversalMenu c i _ menu (everyRelevantBill c m seats all)
  rw [Finset.sum_sub_distrib] at ex
  simp only [gap, Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp] at sub
  rw [exactPayroll,wage]
  change _ ≤ ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega

theorem oneRepricedPhysicalBankWithNaturalDivisors (c:Sheet)(q:Board)(m d:ℕ)(dGood:d∈Icc 1 40)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:c.menu=naturalDivisors)(all:allPayments c m)(pos:0<c.scale)
 (w:Cell→Cell→ℤ)(floor:ℤ)(income:floor ≤ bank c.scale (fun _=>w) q d)
 (enough:∀i,w i (q i)≤c.pay d i (q i)+gap c i (q i)):
 c.scale*original q + (floor-c.low d) ≤ c.total:=by
 have old:=sumOfPaidRowGapsAndActualDivisorWithNaturalDivisors c q m held per seats menu all pos Finset.univ d dGood
 have transfer : (∑i:Cell,w i (q i))≤ ∑i:Cell,(c.pay d i (q i)+gap c i (q i)):=
  Finset.sum_le_sum (fun i _=>enough i)
 rw [Finset.sum_add_distrib] at transfer
 unfold bank at old
 change floor ≤ c.scale * scatter d q + ∑i, w i (q i) at income
 omega

end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
inductive Piece where
 | axis (which:Bool)(row:Array ℤ)
 | cell (w:Array ℤ)
 | one (r u v:ℤ)
def axisParts(v:AxisPrices)(i:Cell):List Piece:=
 let j:=v.p.slot i
 if j<v.p.unpinned.size then [.axis v.a (v.rows[j]?.getD #[])] else []
def pieces(t:Tariff)(r:ℤ)(i:Cell):List Piece:= match t with
 | .parity|.frozen _=>[]
 | .one z a=>if i=a then [.one r z.offX z.offY] else []
 | .two p=>(if i=p.a then [.cell p.wageA]else[])++(if i=p.b then [.cell p.wageB]else[])
 | .axes v w=>axisParts v i++axisParts w i
def price(s:Cell):Piece→ℤ
 | .axis a v=>v[(coordinate a s).val]?.getD 0
 | .cell w=>valueAt w s
 | .one r u v=> -(r*((u+x s)^2+(v+y s)^2))
theorem trueAxisParts (v:AxisPrices)(i s:Cell):((axisParts v i).map (price s)).sum=v.fee i s:=by
 by_cases h:v.p.slot i<v.p.unpinned.size <;> simp [axisParts,AxisPrices.fee,singleAxisDue,h,price,RealPhysicalNineAxis.get]
theorem truePieces (t:Tariff)(r:ℤ)(i s:Cell):((pieces t r i).map (price s)).sum=t.wage r i s:=by
 cases t with
 | parity=>rfl
 | frozen z=>rfl
 | one z a=>by_cases h:i=a <;> simp [pieces,Tariff.wage,singleFee,price,h]
 | two p=>
   by_cases ha:i=p.a <;> by_cases hb:i=p.b <;> simp [pieces,Tariff.wage,PairPrices.fee,twoRowFee,ha,hb,price]
   all_goals split <;> simp [price]
 | axes v w=>simp [pieces,Tariff.wage,List.map_append,List.sum_append,trueAxisParts]
def charges(c:Sheet)(i:Cell)(ds:List ℕ):List Piece:=ds.flatMap fun d=>pieces (c.purse d) (c.rate d) i
theorem trueCharges(c:Sheet)(i s:Cell)(ds:List ℕ)(h:ds.Nodup):((charges c i ds).map (price s)).sum=∑d∈ds.toFinset,c.pay d i s:=by
 induction ds with
 | nil=>simp [charges]
 | cons d t ih=>
  have ht:=List.nodup_cons.mp h
  have rest:=ih ht.2
  simpa [charges,List.map_append,List.sum_append,truePieces,ht.1,Sheet.pay] using congrArg (fun z:ℤ=>(c.purse d).wage (c.rate d) i s+z) rest
def divisorsAt(i:Cell):List ℕ:=((List.range 40).map (fun n=>n+1)).filter (fun d=>decide (d∣i.val+1))
theorem uniqueDivisors:∀i:Cell,(divisorsAt i).Nodup:=by decide +kernel
theorem actualDivisors:∀i:Cell,(divisorsAt i).toFinset=(Icc 1 40).filter (fun d:ℕ=>d∣i.val+1):=by decide +kernel
theorem physicallyListed (c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):
 c.salary i s=c.scale*fastMass i*(x s^2+y s^2)+((charges c i (divisorsAt i)).map (price s)).sum:=by
 rw [trueCharges _ _ _ _ (uniqueDivisors i),Sheet.salary]
 have ee:c.contributors i=(divisorsAt i).toFinset:=by
  unfold Sheet.contributors;rw [menu,trueUniversalMenu,actualDivisors]
 rw [ee]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open SharedBank
def signedIndex(k:Fin 9):ℤ:=2*(k.val:ℤ)-8
def axisValue (t:Bool)(k:Fin 9):Piece→ℤ
 | .axis a row=>if a=t then row[k.val]?.getD 0 else 0
 | .cell _=>0
 | .one r u v=> -(r*((if t then v else u)+signedIndex k)^2)
def wholeCell(s:Cell):Piece→ℤ
 | .cell w=>valueAt w s
 | _=>0
theorem separateOne(k:Piece)(s:Cell):price s k=axisValue false (coordinate false s) k+
 axisValue true (coordinate true s) k+wholeCell s k:=by
 cases k with
 | axis a r=>cases a <;> simp [price,axisValue,wholeCell]
 | cell w=>simp [price,axisValue,wholeCell]
 | one r u v=>
   have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
   have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
   simp only [price,axisValue,wholeCell,Bool.false_eq_true,if_false,if_true,ex,ey]
   ring
def cashOnly : Piece→Option (Array ℤ)
 | .cell w=>some w
 | _=>none
def totalAt(s:Cell)(ls:List (Array ℤ)):ℤ:=(ls.map (fun x=>valueAt x s)).sum
theorem splitAll(ls:List Piece)(s:Cell):(ls.map (price s)).sum=
 (ls.map (axisValue false (coordinate false s))).sum+
 (ls.map (axisValue true (coordinate true s))).sum+totalAt s (ls.filterMap cashOnly):=by
 induction ls with
 | nil=>simp [totalAt]
 | cons x xs ih=>
  have hx:=separateOne x s
  cases x <;> simp [List.filterMap_cons,cashOnly,totalAt,List.map_cons,List.sum_cons,wholeCell] at hx ih ⊢ <;> linarith
def nine (f:Fin 9→ℤ):Array ℤ:=((List.finRange 9).map f).toArray
theorem atNine (f:Fin 9→ℤ)(k:Fin 9):(nine f)[k.val]?.getD 0=f k:=by simp [nine,List.getElem?_eq_getElem,k.isLt]
structure PhysicalRows where
 rowTariff : Array ℤ
 colTariff : Array ℤ
 exceptionallyCoupled : List (Array ℤ)
def compileOwner(c:Sheet)(i:Cell):PhysicalRows:=
 let ls:=charges c i (divisorsAt i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2+(ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
def atSeat(p:PhysicalRows)(s:Cell):ℤ:=
 (p.rowTariff[(coordinate false s).val]?.getD 0)+(p.colTariff[(coordinate true s).val]?.getD 0)+totalAt s p.exceptionallyCoupled
theorem correctTable(c:Sheet)(i s:Cell)(menu:c.menu=naturalDivisors):c.salary i s=atSeat (compileOwner c i) s:=by
 have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
 have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
 rw [physicallyListed c i s menu,splitAll]
 simp only [atSeat,compileOwner,atNine,ex,ey]
 ring
def ownerPaid(c:Sheet)(m:ℕ)(i:Cell):Bool:=
 let rates:=compileOwner c i
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat rates s≤c.row i+c.col s) else true
theorem ownerPaidIsTruePhysicalRow(c:Sheet)(m:ℕ)(i:Cell)(menu:c.menu=naturalDivisors)(paid:ownerPaid c m i=true):c.simpleRow m i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have real:=List.all_eq_true.mp paid s hs
 simpa only [correctTable c i s menu] using real
def originalOwnerPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=(List.finRange 9).all fun k=>ownerPaid c m (tile j k)
theorem genuineWages(c:Sheet)(m:ℕ)(j:Fin 9)(menu:c.menu=naturalDivisors)(h:originalOwnerPage c m j=true):paidOwnerPage c m j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact ownerPaidIsTruePhysicalRow _ _ _ menu (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open SharedBank FactoredOwners
abbrev Id := Fin 9
def mr (s:Cell):Id:=coordinate false s
def mc (s:Cell):Id:=coordinate true s
theorem rebuilt (s:Cell):tile (mr s) (mc s)=s:=by revert s;decide +kernel
theorem px (s:Cell):signedIndex (mr s)=x s:=(signedIsCoordinate false s).symm
theorem py (s:Cell):signedIndex (mc s)=y s:=(signedIsCoordinate true s).symm

def top:ℤ:=2^60
def columnCost (rate v:ℤ)(w:Array ℤ)(b p k:Id):ℤ:=
 rate*(v+signedIndex b+signedIndex k)^2+valueAt w (tile p k)
def entry (ok:Cell→Bool)(rate v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id):ℤ:=
 if ok (tile p k) && !(skip && b==k) then columnCost rate v w b p k else top
def floorAt (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p:Id):ℤ:=
 ((List.finRange 9).map (entry ok r v w skip b p)).foldl min top
theorem isFloor (ok:Cell→Bool)(r v:ℤ)(w:Array ℤ)(skip:Bool)(b p k:Id)
 (h:ok (tile p k)=true)(apart:skip=true→b≠k):
 floorAt ok r v w skip b p ≤ columnCost r v w b p k:=by
 apply RealPhysicalNineAxis.SelfPaid.foldMinMember
 apply List.mem_map.mpr
 refine ⟨k,List.mem_finRange _,?_⟩
 cases skip with
 | false=>simp [entry,h]
 | true=>simp [entry,h,apart rfl]

def matrix (f:Id→Id→ℤ):Array (Array ℤ):=Array.ofFn fun b=>nine (f b)
def cell (a:Array (Array ℤ))(b p:Id):ℤ:=((a[b.val]?.getD #[])[p.val]?).getD 0
theorem lookup (f:Id→Id→ℤ)(b p:Id):cell (matrix f) b p=f b p:=by
 simp [matrix,cell,Array.getElem?_eq_getElem,b.isLt,atNine]

def trueBill (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ):Bool:=
 let full:=matrix (floorAt okB r v z false)
 let apart:=matrix (floorAt okB r v z true)
 (List.finRange 81).all fun s=>if okA s then (List.finRange 9).all fun p=>
    decide (lim≤r*(u+x s+signedIndex p)^2 + valueAt w s +
     cell (if mr s=p then apart else full) (mc s) p) else true

theorem paysRows (okA okB:Cell→Bool)(r u v lim:ℤ)(w z:Array ℤ)
 (paid:trueBill okA okB r u v lim w z=true)(s:Cell):
 pairSeatRows okA okB r u v lim w z s=true:=by
 unfold pairSeatRows
 split
 next ha=>
  apply List.all_eq_true.mpr
  intro t _
  split
  next ht=>
   apply decide_eq_true
   obtain ⟨hb,hne⟩:=Bool.and_eq_true_iff.mp ht
   have ne:s≠t:=by simpa using hne
   have hg:=List.all_eq_true.mp paid s (List.mem_finRange _)
   simp only [ha,if_true] at hg
   have hp:=of_decide_eq_true (List.all_eq_true.mp hg (mr t) (List.mem_finRange _))
   have ht':okB (tile (mr t) (mc t))=true:=by simpa only [rebuilt] using hb
   by_cases same:mr s=mr t
   · have ac:mc s≠mc t:=by
       intro h
       exact ne (calc s=tile (mr s) (mc s):=(rebuilt s).symm
                      _=tile (mr t) (mc t):=by rw [same,h]
                      _=t:=rebuilt t)
     have low:=isFloor okB r v z true (mc s) (mr t) (mc t) ht' (fun _=>ac)
     simp only [same,if_pos,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
   · have low:=isFloor okB r v z false (mc s) (mr t) (mc t) ht' (by simp)
     simp only [if_neg same,lookup,px] at hp
     simp only [columnCost,py,rebuilt] at low
     unfold physicalPairBill
     nlinarith only [hp,low]
  next=>rfl
 next=>rfl
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant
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
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤8*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<8*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 9).map (proposed rows large j old z)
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
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤8*j,p j z≤d*large)
 (arc:∀j<n,∀z≤8*j,∀c:Fin 9,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤8*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤8*n:=by have:=List.mem_range.mp hz;omega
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
 (per:∀j<n,∀c:Fin 9,look g j+a*(c.val:ℤ)≤d*get rows j c.val):
 ∀j<n,∀z≤8*j,∀c:Fin 9,affine a g (j+1) (z+c.val)≤affine a g j z+d*get rows j c.val:=by
 intro j hj z _ c
 have h:=per j hj c
 simp only [affine,Finset.sum_range_succ,Nat.cast_add,mul_add]
 linarith
end RealPhysicalNineAxis.SelfPaid.RationalMinorant
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def bill (A s a u : ℤ) := A*(s+2*u)^2+a*u
theorem lowerAtCheckedSeat (A s a limit k z:ℤ) (hA:0≤A)(lim0:0≤z)(lim1:z≤limit)
 (left:k=0 ∨ 4*A*(s+2*k-1)+a≤0)
 (right:k=limit ∨ 0≤4*A*(s+2*k+1)+a) : bill A s a k≤bill A s a z := by
 have ident:bill A s a z-bill A s a k=(z-k)*(4*A*(s+z+k)+a):=by unfold bill;ring
 rw [←sub_nonneg,ident]
 rcases lt_trichotomy k z with lk|eq|rk
 · have one:0≤z-k-1:=by omega
   have rs:=right.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:0≤4*A*(s+z+k)+a:=by nlinarith only [rs,extra]
   exact mul_nonneg (by omega) q
 · simp [eq]
 · have one:0≤k-z-1:=by omega
   have ls:=left.resolve_left (by omega)
   have extra:=mul_nonneg (show 0≤4*A by positivity) one
   have q:4*A*(s+z+k)+a≤0:=by nlinarith only [ls,extra]
   exact mul_nonneg_of_nonpos_of_nonpos (by omega) q
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
def least (W:Table)(j:ℕ)(a:ℤ):ℤ :=
 ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)).foldl min (840*get W j 0)
theorem least_le (W:Table)(j:ℕ)(a:ℤ)(c:Fin 9):least W j a≤840*get W j c.val-a*(c.val:ℤ):=by
 apply foldMinMember
 exact List.mem_map.mpr ⟨c.val,List.mem_range.mpr c.isLt,rfl⟩
def balance (W:Table)(a:ℤ):ℕ→ℤ
 | 0 => 0
 | j+1 => balance W a j+least W j a
def allowance (W:Table):ℕ→ℤ
 | 0 => 0
 | j+1 => allowance W j+max 0 (840*get W j 0)
theorem allowance_mono(W:Table):Monotone (allowance W):=by
 apply monotone_nat_of_le_succ
 intro j
 have h:=le_max_left (0:ℤ) (840*get W j 0)
 simp only [allowance]
 omega
theorem balance_le(W:Table)(a:ℤ)(j:ℕ):balance W a j≤allowance W j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:=foldMinStart ((List.range 9).map fun c=>840*get W j c-a*(c:ℤ)) (840*get W j 0)
  have h':least W j a ≤ max 0 (840*get W j 0):=le_trans h (le_max_right _ _)
  exact add_le_add ih h'
def roof (W:Table)(a:ℤ)(j z:ℕ):ℤ:=balance W a j+a*(z:ℤ)
def onePoint (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Prop :=
 0≤r ∧ k≤8*n ∧ allowance W n + max 0 a * ((8*n:ℕ):ℤ)≤840*large ∧
 (k=0 ∨ 4*(840*r)*(s+2*(k:ℤ)-1)+a≤0) ∧
 (k=8*n ∨ 0≤4*(840*r)*(s+2*(k:ℤ)+1)+a) ∧
 840*f≤bill (840*r) s a (k:ℤ)+balance W a n
instance (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ):Decidable (onePoint W n a r s f large k):=by unfold onePoint;infer_instance
theorem certifiesAll (W:Table)(n:ℕ)(a r s f large:ℤ)(k:ℕ)
 (h:onePoint W n a r s f large k):finalCheck n r s f large W=true:=by
 obtain ⟨hr,_,hroof,left,right,paid⟩:=h
 apply ordinaryFinalCheckOfPotentials W large 840 n (roof W a) r s f (by decide)
 · simp [roof,balance]
 · intro j hj z hz
   have b:=le_trans (balance_le W a j) (allowance_mono W hj)
   have az: a*(z:ℤ) ≤ max 0 a*((8*n:ℕ):ℤ):=by
    calc a*(z:ℤ) ≤ max 0 a*(z:ℤ):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
         _ ≤ max 0 a*((8*n:ℕ):ℤ):=mul_le_mul_of_nonneg_left (by exact_mod_cast (show z≤8*n by omega)) (le_max_left _ _)
   exact le_trans (add_le_add b az) hroof
 · intro j _ z _ c
   have step:=least_le W j a c
   simp only [roof,balance,Nat.cast_add,mul_add]
   linarith only [step]
 · intro z hz
   have zl:(0:ℤ)≤(z:ℤ):=by positivity
   have zu:(z:ℤ)≤((8*n:ℕ):ℤ):=by exact_mod_cast hz
   have h:=lowerAtCheckedSeat (840*r) s a ((8*n:ℕ):ℤ) (k:ℤ) (z:ℤ) (by positivity) zl zu
     (left.imp (fun e=>by exact_mod_cast e) id)
     (right.imp (fun e=>by exact_mod_cast e) id)
   unfold bill at paid h
   unfold tax roof
   nlinarith only [paid,h]
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.PhysicalOneCoordinate
end

section
namespace RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/-- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((8*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 9,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (8*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((8*j:ℕ):ℤ)):=by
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
end RealPhysicalNineAxis.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
theorem physicalAxisFromPrefix(v:AxisPrices)(f:Frame)(r a:ℤ)(w:Array ℤ)
 (shift:(∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift)
 (cert:ExplicitOriginalPrefix.test v.rows v.p.unpinned.size 840 a r v.shift v.floor v.large w):v.numerics f r:=
 ⟨shift,ExplicitOriginalPrefix.sound _ _ _ _ _ _ _ _ _ cert⟩
theorem axesPaidFromTwoOriginalPrefixes(t:Tariff)(x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(same:t=.axes x y)
 (hx:x.a=false)(hy:y.a=true)(xt:x.p.truth f d)(yt:y.p.truth f d)(xn:x.numerics f r)(yn:y.numerics f r):t.quickAccept f m d r=true:=by
 rw [same];exact decide_eq_true ⟨hx,hy,xt,xn,yt,yn⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank RealPhysicalNineAxis.SelfPaid.RationalMinorant
def minimumBill(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-8*(v.p.unpinned.size:ℤ)=v.shift ∧
 PhysicalOneCoordinate.onePoint v.rows v.p.unpinned.size a r v.shift v.floor v.large k
instance(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ):Decidable (minimumBill v f r a k):=by unfold minimumBill;infer_instance
theorem enoughAtOneSeat(v:AxisPrices)(f:Frame)(r a:ℤ)(k:ℕ)(h:minimumBill v f r a k):v.numerics f r:=
 ⟨h.1,PhysicalOneCoordinate.certifiesAll _ _ _ _ _ _ _ _ h.2⟩
def exactPairAtMinimum(t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ):Bool:=
 match t with | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ y.p.truth f d ∧ minimumBill x f r a k ∧ minimumBill y f r b l) | _=>false
theorem acceptsTheOriginalBank (t:Tariff)(f:Frame)(m d:ℕ)(r a b:ℤ)(k l:ℕ)
 (h:exactPairAtMinimum t f m d r a b k l=true):t.quickAccept f m d r=true:=by
 cases t with
 | parity=>simp [exactPairAtMinimum] at h
 | frozen z=>simp [exactPairAtMinimum] at h
 | one z w=>simp [exactPairAtMinimum] at h
 | two z=>simp [exactPairAtMinimum] at h
 | axes x y=>
   obtain ⟨xa,ya,xt,yt,xr,yr⟩:=of_decide_eq_true h
   exact axesPaidFromTwoOriginalPrefixes _ x y f m d r rfl xa ya xt yt (enoughAtOneSeat x f r a k xr) (enoughAtOneSeat y f r b l yr)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualDonorsAtNineFrame(f:Frame)(d:ℕ):Donors:=
 let ary:List Cell:=(List.finRange 81).filter fun j=>decide (d ∣ j.val+1)
 let available:=ary.filter fun i=>decide (i ∉ f.pinned)
 let frozen:=ary.filter fun i=>decide (i ∈ f.pinned)
 ⟨available.toArray,frozen.toArray,((List.finRange 81).map fun i=>available.idxOf i).toArray⟩
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def actualMinimumCostAtSlope(rows:RealPhysicalNineAxis.Table)(j:ℕ)(a:ℤ):ℤ:=
 (List.range 9).foldl (fun best c=>min best (840*RealPhysicalNineAxis.get rows j c-a*(c:ℤ))) (840*RealPhysicalNineAxis.get rows j 0)
def actualCumulativePrefixes(rows:RealPhysicalNineAxis.Table)(n:ℕ)(a:ℤ):Array ℤ:=
 (List.range n).foldl (fun (v:Array ℤ) j=>v.push (v.back!+actualMinimumCostAtSlope rows j a)) #[0]
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
open Finset SharedBank
def seatEntry(l:List Cell)(i:ℕ):Cell:=l[i]?.getD 0
theorem seatEntry_eq(l:List Cell)(i:ℕ)(hi:i<l.length):seatEntry l i=l[i]:=by
 simp [seatEntry,List.getElem?_eq_getElem hi]
theorem supportOfPhysicalList(l:List Cell):supported l.length (seatEntry l)=l.toFinset:=by
 ext i
 simp only [supported,Finset.mem_image,Finset.mem_range,List.mem_toFinset]
 constructor
 · rintro ⟨j,hj,rfl⟩
   rw [seatEntry_eq _ _ hj]
   exact List.getElem_mem hj
 · intro h
   obtain ⟨j,hj,e⟩:=List.mem_iff_getElem.mp h
   exact ⟨j,hj,(seatEntry_eq _ _ hj).trans e⟩
theorem separatePhysicalList(l:List Cell)(h:l.Nodup):separate l.length (seatEntry l):=by
 intro j hj k hk eq
 have hj':j<l.length:=Finset.mem_range.mp hj
 have hk':k<l.length:=Finset.mem_range.mp hk
 exact h.getElem_inj_iff.mp (by simpa only [seatEntry_eq _ _ hj',seatEntry_eq _ _ hk'] using eq)
def physicalDonorsFromLists (u v:List Cell):Donors :=
 ⟨u.toArray,v.toArray,((List.finRange 81).map fun i=>u.idxOf i).toArray⟩
theorem trueUnpaid (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).free i=seatEntry u i:=by simp [physicalDonorsFromLists,Donors.free,seatEntry]
theorem trueHeld (u v:List Cell)(i:ℕ):(physicalDonorsFromLists u v).frozen i=seatEntry v i:=by simp [physicalDonorsFromLists,Donors.frozen,seatEntry]
theorem trueSlot (u v:List Cell)(i:Cell):(physicalDonorsFromLists u v).slot i=u.idxOf i:=by
 simp [physicalDonorsFromLists,Donors.slot,List.getElem?_eq_getElem,i.isLt]
theorem genuinePrintedOwnerLists (f:Frame)(d:ℕ):(actualDonorsAtNineFrame f d).truth f d:=by
 let xs:List Cell:=(List.finRange 81).filter fun i=>decide (d∣i.val+1)
 let u:=xs.filter fun i=>decide (i ∉ f.pinned)
 let v:=xs.filter fun i=>decide (i ∈ f.pinned)
 change (physicalDonorsFromLists u v).truth f d
 have hu:u.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have hv:v.Nodup:=((List.nodup_finRange 81).filter _).filter _
 have su:(physicalDonorsFromLists u v).unpinned.size=u.length:=by simp [physicalDonorsFromLists]
 have sv:(physicalDonorsFromLists u v).pinned.size=v.length:=by simp [physicalDonorsFromLists]
 unfold Donors.truth
 simp only [su,sv,funext (trueUnpaid u v),funext (trueHeld u v),supportOfPhysicalList,trueSlot]
 refine ⟨?_,?_,separatePhysicalList u hu,separatePhysicalList v hv,?_,?_⟩
 · ext i
   simp [labels,u,v,xs]
   tauto
 · rw [Finset.disjoint_left]
   intro i h1 h2
   simp [u,v] at h1 h2
   tauto
 · intro j hj
   have p:seatEntry v j∈v:=by rw [seatEntry_eq _ _ (Finset.mem_range.mp hj)];exact List.getElem_mem _
   simpa [v] using (List.mem_filter.mp p).2
 · intro i j
   have hj : j.val<u.length:=by simpa [physicalDonorsFromLists] using j.isLt
   rw [seatEntry_eq u j.val hj]
   constructor
   · intro eq
     subst i
     exact (List.get_idxOf hu ⟨j.val,hj⟩).symm
   · intro eq
     have hi:u.idxOf i<u.length:=by omega
     have e:u[u.idxOf i]=i:=List.idxOf_get hi
     simpa only [←eq] using e.symm
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
def trueAxis (f:Frame)(d:ℕ)(v:AxisPrices):AxisPrices := {v with p:=actualDonorsAtNineFrame f d}
def canonicalPurse (t:Tariff)(f:Frame)(d:ℕ):Tariff:= match t with
 | .axes x y=>.axes (trueAxis f d x) (trueAxis f d y)
 | t=>t
abbrev Contact := (ℤ×ℕ)×(ℤ×ℕ)
def numericalPayment(x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Prop :=
 match w with
 | some ((a,k),(b,l))=>minimumBill x f r a k ∧ minimumBill y f r b l
 | none=>x.numerics f r ∧ y.numerics f r
instance (x y:AxisPrices)(f:Frame)(r:ℤ)(w:Option Contact):Decidable (numericalPayment x y f r w):=by
 cases w with | none=>unfold numericalPayment;infer_instance | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;unfold numericalPayment;infer_instance
def originalBill (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:= match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ numericalPayment (trueAxis f d x) (trueAxis f d y) f r w)
 | t=>t.quickAccept f m d r
theorem originalBillPays (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:originalBill t f m d r w=true):(canonicalPurse t f d).quickAccept f m d r=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | two z=>exact h
 | axes x y=>
   obtain ⟨xa,ya,Z⟩:=of_decide_eq_true h
   apply axesPaidFromTwoOriginalPrefixes _ (trueAxis f d x) (trueAxis f d y) f m d r rfl xa ya (genuinePrintedOwnerLists f d) (genuinePrintedOwnerLists f d)
   · cases w with
     | none=>exact Z.1
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r a k Z.1
   · cases w with
     | none=>exact Z.2
     | some p=>rcases p with ⟨⟨a,k⟩,⟨b,l⟩⟩;exact enoughAtOneSeat _ f r b l Z.2
def physicalContactsPage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;originalBill (c.purse d) c.frame m d (c.rate d) (w d)
theorem allBillsFromPhysicalContacts(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)
 (same:∀(j:Fin 10)(k:Fin 4),let d:=divisor j k;canonicalPurse (c.purse d) c.frame d=c.purse d)
 (owners:∀j:Fin 9,paidOwnerPage c m j=true)
 (bills:∀j:Fin 10,physicalContactsPage c m w j=true):allPayments c m:=by
 refine ⟨owners,?_⟩
 intro j
 apply List.all_eq_true.mpr
 intro k hk
 have g:=List.all_eq_true.mp (bills j) k hk
 have got:=originalBillPays _ _ _ _ _ _ g
 simpa only [same j k] using got
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
open Finset SharedBank
def payInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact):Bool:=
 match t with
 | .two p=>decide (p.truth f d ∧
  (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
  (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
  trueBill (mb m) (mb m) r p.offX p.offY p.floor p.wageA p.wageB=true)
 | _=>originalBill t f m d r w
theorem restoreInvoice (t:Tariff)(f:Frame)(m d:ℕ)(r:ℤ)(w:Option Contact)
 (h:payInvoice t f m d r w=true):originalBill t f m d r w=true:=by
 cases t with
 | parity=>exact h
 | frozen z=>exact h
 | one z w=>exact h
 | axes x y=>exact h
 | two p=>
    obtain ⟨hp,hx,hy,hz⟩:=of_decide_eq_true h
    apply decide_eq_true
    exact ⟨hp,hx,hy,paysRows _ _ _ _ _ _ _ _ hz⟩

def certificatePage(c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10):Bool:=
 (List.finRange 4).all fun k=>let d:=divisor j k;payInvoice (c.purse d) c.frame m d (c.rate d) (w d)
theorem restorePage (c:Sheet)(m:ℕ)(w:ℕ→Option Contact)(j:Fin 10)(h:certificatePage c m w j=true):
 physicalContactsPage c m w j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact restoreInvoice _ _ _ _ _ _ (List.all_eq_true.mp h k hk)
end RealNineGridDual.ReifiedOriginal.PublicNineGrid.PairedColumns
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard
section
/- The centered coordinates are those of the reduction. Split the ordered
sum before taking its natural-number half, then expand the common divisor
and evaluate each resulting second moment. -/

namespace DelacorteNinePhysicalMomentProof
open Finset

private theorem double {N : ℕ} (f : Fin N → Fin N → ℕ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2 * ((∑ i, ∑ j, f i j) / 2) = ∑ i, ∑ j, f i j := by
  let g (i j : Fin N) := if i < j then f i j else 0
  have he : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [g, h, h.not_gt]
    · simp [g, hz]
    · simp [g, h, h.not_gt, hf j i]
  have h : (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, g i j := by
    simp only [he, sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => g j i)]
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem divisors {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    (Nat.gcd (i.val+1) (j.val+1)).divisors =
      (Icc 1 (N/2)).filter (fun d => d ∣ i.val+1 ∧ d ∣ j.val+1) := by
  have hp := Nat.gcd_pos_of_pos_left (j.val+1) (Nat.succ_pos i.val)
  ext d
  rw [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hi,hj⟩,_⟩
    have hd := Nat.pos_of_dvd_of_pos hi (Nat.succ_pos _)
    have hlim (x : Fin N) (hx : d ∣ x.val+1) (h : N/2 < d) : x.val+1 = d := by
      obtain ⟨k,hk⟩ := hx
      rcases k with _|(_|k)
      · simp at hk
      · simpa using hk
      · have := Nat.mul_le_mul_left d (show 2 ≤ k+1+1 by omega)
        omega
    refine ⟨⟨hd, ?_⟩, hi,hj⟩
    by_contra! h
    exact hne (Fin.ext (by have hi₁ := hlim i hi h; have hj₁ := hlim j hj h; omega))
  · exact fun h => ⟨h.2, hp.ne'⟩

private theorem moment {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

end DelacorteNinePhysicalMomentProof

open Finset DelacorteNinePhysicalMomentProof OMA.S_oeis_a261177

/- Adapted from the accepted general normalization, upstream proof adeb4a8e. -/
theorem DelacorteNinePhysicalMomentProof.normalized :
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n × Fin n)),
    let g : Fin (n*n) → Fin n × Fin n := fun i => σ.symm (finProdFinEquiv.symm i)
    let x := fun i => 2 * ((g i).1.val : ℤ) - (n-1 : ℤ)
    let y := fun i => 2 * ((g i).2.val : ℤ) - (n-1 : ℤ)
    4 * (val n (fun p => (finProdFinEquiv (σ p)).val + 1) : ℤ) =
      ∑ d ∈ Icc 1 (n*n/2),
        let s := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
        (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, (x i ^ 2 + y i ^ 2)) -
          (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2) := by
  intro n σ
  let e : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  let X (i : Fin (n*n)) := ((e i).1.val : ℤ)
  let Y (i : Fin (n*n)) := ((e i).2.val : ℤ)
  let x i := 2 * X i - ((n:ℤ)-1)
  let y i := 2 * Y i - ((n:ℤ)-1)
  let F (i j : Fin (n*n)) := Nat.gcd (i.val+1) (j.val+1) *
    ((X i-X j)^2 + (Y i-Y j)^2).toNat
  let s (d : ℕ) := univ.filter (fun i : Fin (n*n) => d ∣ i.val + 1)
  let D := Icc 1 (n*n/2)
  let A (i j : Fin (n*n)) := (x i - x j)^2 + (y i - y j)^2
  have hz (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by
    unfold F
    rw [Nat.gcd_comm, show (X i-X j)^2 = (X j-X i)^2 by ring, show (Y i-Y j)^2 = (Y j-Y i)^2 by ring]
  have hv : OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (σ p)).val + 1) = (∑ i, ∑ j, F i j) / 2 := by
    unfold OMA.S_oeis_a261177.val
    congr 1
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e]
    simp [F, X, Y, e, Nat.mod_add_div]
  have hpair (i j) : 4 * (F i j : ℤ) =
      ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 := by
    by_cases h : i = j
    · subst j; simp [hz, A]
    rw [← sum_filter, ← divisors i j h, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    unfold F A x y
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by positivity)]
    ring
  dsimp only
  rw [hv]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  have he : 2 * (↑((∑ i, ∑ j, F i j) / 2) : ℤ) = ↑(∑ i, ∑ j, F i j) := by
    exact_mod_cast DelacorteNinePhysicalMomentProof.double F hs hz
  rw [mul_left_comm, he]
  conv_lhs => simp only [Nat.cast_sum, mul_sum, hpair]
  conv_rhs => rw [mul_sum]
  rw [show (∑ i, ∑ j, ∑ d ∈ D, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      ∑ d ∈ D, ∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0 from by
    rw [sum_comm (s := D)]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  apply sum_congr rfl
  intro d _
  have hsum : (∑ i, ∑ j, if d ∣ i.val+1 ∧ d ∣ j.val+1 then (d.totient : ℤ) * A i j else 0) =
      (d.totient : ℤ) * ∑ i ∈ s d, ∑ j ∈ s d, A i j := by
    simp only [s, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : d ∣ i.val+1 <;> simp [hi, mul_sum]
  rw [hsum]
  simp only [A, sum_add_distrib, moment]
  change _ = 2 * ((d.totient : ℤ) * ((↑(s d).card : ℤ) * ((∑ i ∈ s d, x i ^ 2) +
    ∑ i ∈ s d, y i ^ 2) - (∑ i ∈ s d, x i)^2 - (∑ i ∈ s d, y i)^2))
  ring
namespace DelacorteNinePhysical
open Finset OMA.S_oeis_a261177
abbrev Cell := Fin 81
abbrev Square := Fin 9 × Fin 9
abbrev Board := Equiv.Perm Cell
def grid (q : Board) : Cell ≃ Square := q.trans (finProdFinEquiv (m:=9) (n:=9)).symm
def X (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).1.val) : ℤ)) - 8
def Y (i : Cell) : ℤ := 2 * (((((finProdFinEquiv (m:=9) (n:=9)).symm i : Square).2.val) : ℤ)) - 8
def donors (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def charge (q : Board) (d : ℕ) : ℤ :=
 let s := donors d
 (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((X (q i)) ^ 2 + (Y (q i)) ^ 2)) -
  (∑ i ∈ s, X (q i)) ^ 2 - (∑ i ∈ s, Y (q i)) ^ 2)
def physical (q : Board) := val 9 (fun p => ((grid q).symm p).val + 1)
theorem fortyRealDivisors (q : Board) :
    4 * (physical q : ℤ) = ∑ d ∈ Icc 1 40, charge q d := by
  let σ : Equiv.Perm Square := (grid q).symm.trans (finProdFinEquiv (m:=9) (n:=9)).symm
  have v := DelacorteNinePhysicalMomentProof.normalized 9 σ
  simpa [physical,charge,donors,X,Y,σ,grid] using v
end DelacorteNinePhysical
end

section
open Finset
namespace DelacorteNinePhysical
theorem scorePaysTheRealSalary (q : Board) :
    4 * (physical q : ℤ) = RealNineGridDual.original q := by
  rw [fortyRealDivisors]
  have hx (s : Cell) : X s = RealNineGridDual.x s := by rfl
  have hy (s : Cell) : Y s = RealNineGridDual.y s := by rfl
  have hl (d : ℕ) : donors d = RealNineGridDual.labels d := by rfl
  unfold RealNineGridDual.original RealNineGridDual.moment RealNineGridDual.mass
  change _ = (∑ i : Cell, (∑ d ∈ Icc 1 40, if i ∈ OriginalNineGridArithmetic.labels d then
    (d.totient : ℤ) * ((OriginalNineGridArithmetic.labels d).card : ℤ) else 0) *
    ((RealNineGridDual.x (q i))^2 + (RealNineGridDual.y (q i))^2)) - _
  rw [OriginalNineGridArithmetic.interchange,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have sameLabels : OriginalNineGridArithmetic.labels d=RealNineGridDual.labels d := rfl
  simp only [charge,RealNineGridDual.scatter,hx,hy,hl,sameLabels]
  change (d.totient:ℤ) * (((RealNineGridDual.labels d).card:ℤ) * _ - _ - _) =
    (d.totient:ℤ) * ((RealNineGridDual.labels d).card:ℤ) * _ - (d.totient:ℤ) * (_ + _)
  ring
theorem unflatten (q : Cell ≃ Square) : physical (q.trans finProdFinEquiv) =
   OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := by
  simp [physical, grid]
end DelacorteNinePhysical
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem simultaneousPhysicalSeatTolls (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(owners:Finset Cell):
 c.scale*original q + (∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤c.total:=by
 have positive (j:Cell):0≤c.row j+c.col (q j)-c.salary j (q j):=by
  apply sub_nonneg.mpr
  exact of_decide_eq_true (everyRelevantRow c m seats all j) (q j) (c.permitted q held per j)
 have one:(∑i∈owners,(c.row i+c.col (q i)-c.salary i (q i)))≤(∑i,c.row i)+(∑s,c.col s)-∑i,c.salary i (q i):=calc
  _≤ ∑i:Cell,(c.row i+c.col (q i)-c.salary i (q i)):=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ owners) (fun j _ _=>positive j)
  _= _:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp q c.col]
 have actual:(∑j,prize c.scale c.pay j (q j))=∑j,c.salary j (q j):=
  Finset.sum_congr rfl fun j _=>c.trueSalary j (q j) menu
 have floor:=Finset.sum_le_sum (s:=Icc 1 40) (genuineBillForOneDivisor c q m pos held seats all)
 rw [exactPayroll,actual]
 change _ ≤ ((∑j,c.row j)+∑s,c.col s)-∑d∈Icc 1 40,c.low d
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end

section
open Finset
namespace RealNineGridDual.ReifiedOriginal.PublicNineGrid
theorem oneOriginalPaidOwnerAllowsOnlyARegion (c:Sheet) (q:Board) (m:Nat)(pos:0<c.scale)
 (held:c.frame.holds q)(per:∀i,c.extra i (q i)=true)(seats:c.frame.matches m)
 (menu:decide c.exactMenu=true)(all:allPayments c m)(i:Cell)(P:Cell→Prop)(target:ℤ)
 (enough:target≤c.scale*original q)
 (outside:∀s,c.extra i s=true → ¬P s → c.total < target+(c.row i+c.col s-c.salary i s)):
 P (q i):=by
 by_contra neg
 have inv:=simultaneousPhysicalSeatTolls c q m pos held per seats menu all ({i}:Finset Cell)
 simp only [Finset.sum_singleton] at inv
 have bad:=outside (q i) (per i) neg
 omega
end RealNineGridDual.ReifiedOriginal.PublicNineGrid
end
end ElevenPhysicalPinsNearBoard
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
def frame : Frame := ⟨{35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2403684539780649413639932
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[35,39,47,59,71,79],#[34,0,34,1,34,2,34,3,34,4,34,5,34,6,34,7,34,8,34,9,34,10,34,11,34,12,34,13,34,14,34,15,34,16,34,34,34,17,34,34,34,18,34,19,34,20,34,34,34,21,34,22,34,23,34,24,34,25,34,34,34,26,34,27,34,28,34,29,34,30,34,34,34,31,34,32,34,33,34,34,34]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148]],(-286),259,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-284),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,38,41,44,50,53,56,62,65,68,74,77,80],#[35,47,59,71],#[23,23,0,23,23,1,23,23,2,23,23,3,23,23,4,23,23,5,23,23,6,23,23,7,23,23,8,23,23,9,23,23,10,23,23,23,23,23,11,23,23,12,23,23,13,23,23,23,23,23,14,23,23,15,23,23,16,23,23,23,23,23,17,23,23,18,23,23,19,23,23,23,23,23,20,23,23,21,23,23,22]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360],#[(-360),(-270),(-180),(-90),0,90,180,270,360]],(-200),720,2^60⟩ ⟨dn3,true,#[#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644],#[(-644),(-483),(-322),(-161),0,161,322,483,644]],(-196),966,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,43,51,55,63,67,75],#[35,39,47,59,71,79],#[14,14,14,0,14,14,14,1,14,14,14,2,14,14,14,3,14,14,14,4,14,14,14,5,14,14,14,6,14,14,14,7,14,14,14,14,14,14,14,14,14,14,14,8,14,14,14,14,14,14,14,9,14,14,14,10,14,14,14,14,14,14,14,11,14,14,14,12,14,14,14,14,14,14,14,13,14,14,14,14,14]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-126),0,2^60⟩ ⟨dn4,true,#[#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288]],(-124),1932,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,29,34,44,49,54,64,69,74],#[39,59,79],#[13,13,13,13,0,13,13,13,13,1,13,13,13,13,2,13,13,13,13,3,13,13,13,13,4,13,13,13,13,5,13,13,13,13,6,13,13,13,13,13,13,13,13,13,7,13,13,13,13,8,13,13,13,13,9,13,13,13,13,13,13,13,13,13,10,13,13,13,13,11,13,13,13,13,12,13,13,13,13,13,13]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148]],(-110),111,2^60⟩ ⟨dn5,true,#[#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288]],(-112),1288,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,41,53,65,77],#[35,47,59,71],#[9,9,9,9,9,0,9,9,9,9,9,1,9,9,9,9,9,2,9,9,9,9,9,3,9,9,9,9,9,4,9,9,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8,9,9,9]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)],#[3988,2991,1994,997,0,(-997),(-1994),(-2991),(-3988)]],(-88),(-7976),2^60⟩ ⟨dn6,true,#[#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072],#[(-2072),(-1554),(-1036),(-518),0,518,1036,1554,2072]],(-84),3108,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,8906,42058,8232,10630,8561,42058,9409,152582],#[0,95330,47669,3246,1178,4094,15471,47245,12326],#[0,424,874911,3765,6682,9080,7530,9928,7859],#[0,2917,5834,8232,11149,9080,11997,9928,12326],#[0,424,848,3765,6682,9080,7530,45288,7859],#[0,2917,26071,8232,11149,9080,13176,9928,12326]],(-62),37453,2^60⟩ ⟨dn8,true,#[#[0,(-247),6997,(-741),(-987),(-419),6997,75,153070],#[0,(-247),(-494),(-741),(-987),(-1234),(-1481),(-1728),(-1975)],#[0,141070,(-494),(-741),176067,95110,(-1481),(-1728),(-1975)],#[0,(-247),(-494),(-741),(-987),(-1234),(-1481),(-1728),(-1975)],#[0,42946,(-494),101306,(-987),(-1234),(-1481),15882,(-1975)],#[0,(-247),(-494),(-741),(-987),(-1234),(-1481),(-1728),(-1975)]],(-46),(-5680),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960],#[(-1960),(-1470),(-980),(-490),0,490,980,1470,1960]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288]],(-54),(-322),2^60⟩
def dn10 : Donors := ⟨#[9,19,29,49,69],#[39,59,79],#[5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-5395),(-6895),6786,718,7178,(-6894),(-5393),11572],#[0,246324,123900,78191,75874,(-3378),165499,(-10209),(-15604)],#[0,687640,7613,6114,584750,(-3378),(-6113),(-10209),(-15604)],#[0,(-2735),(-6831),(-12226),(-7152),(-4613),(-6113),(-10209),(-15604)],#[0,3517,7613,6114,2018,(-2017),(-6113),(-10209),(-15604)]],(-46),(-42716),2^60⟩ ⟨dn10,true,#[#[0,(-4096),(-5274),9947,37850,10551,(-3988),(-2166),60955],#[0,353565,238885,168139,140079,38999,(-3988),(-2166),(-5969)],#[0,1096,437995,558365,587292,425690,(-694),(-1873),(-5969)],#[0,(-802),(-1981),(-6077),(-4255),(-5083),(-987),(-2166),776],#[0,5090,116890,5090,3911,3109,1930,(-2166),(-2968)]],(-48),(-18200),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148],#[(-148),(-111),(-74),(-37),0,37,74,111,148]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288],#[(-1288),(-966),(-644),(-322),0,322,644,966,1288]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,252535,251423,206658,238052,225280,260502,258048,262144],#[0,1147207,114688,982028,936778,733191,466860,356784,262144]],(-32),524288,2^60⟩ ⟨dn12,true,#[#[0,213950,237821,183102,203837,184320,255665,210767,233694],#[0,45056,81920,215864,133519,153999,166287,180446,233694]],(-28),381150,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,19818,74,1488,148,1562,221,21474,496051],#[0,37,74,111,148,33698,221,258,295],#[0,37,28545,111,25335,185,41494,258,295],#[0,37,74,111,148,185,35404,51579,295],#[0,37,74,13791,41840,14256,221,258,17260],#[0,388,77461,111,363373,185,70965,258,295]],(-48),885,2^60⟩ ⟨dn13,true,#[#[0,21140,643,2343,1287,2986,1930,22320,510435],#[0,322,643,965,1287,35792,1930,2252,17089],#[0,322,27382,37740,71900,40714,96030,2252,15918],#[0,3617,643,965,1287,1609,1930,2252,2574],#[0,322,643,15865,43768,16469,1930,2252,31293],#[0,228965,643,246504,1287,1609,52385,2252,2574]],(-48),7720,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-3260),1,13681,41693,14073,2,(-3258),47692],#[0,3180,(-80),15651,90305,26259,2,(-3258),(-6518)],#[0,3180,6360,9621,223597,3262,2,(-3258),(-78)],#[0,65904,6441,9621,6361,3101,(-159),(-3178),3],#[0,(-3260),(-80),3181,6361,6146,2,(-3258),(-6518)]],(-40),(-6676),2^60⟩ ⟨dn14,true,#[#[0,(-5901),(-2319),12903,6820,13507,(-1032),(-3971),25071],#[0,3582,7164,10746,7807,4869,(-1032),(-3971),(-8884)],#[0,5557,9139,12721,9782,148585,1930,(-3971),(-6909)],#[0,3582,9139,12721,9782,4869,1930,(-3477),(-6909)],#[0,316785,9139,12721,9782,4869,139656,(-3971),(-6909)]],(-40),(-8974),2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,9872,5064,(-642),3131,15986,4849,9551,1359],#[0,(-8192),397105,534026,3131,430995,157619,(-3343),1359],#[0,12958,1718,41482,96240,56226,4849,9551,8420],#[0,25014,6622,51990,111120,29425,4849,9551,13324]],(-40),11057,2^60⟩ ⟨dn15,true,#[#[0,17921,13327,19020,13648,21273,13970,18885,23699],#[0,398431,321,5456,13648,8277,194710,5000,10693],#[0,38280,321,40236,89839,41846,17166,36272,10693],#[0,8192,321,6014,13648,19341,11149,16065,10693]],(-40),35034,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,8192,16173,24365,32345,40326,48518,56499,64691],#[0,7981,16173,24153,73383,40326,58386,56499,64479],#[0,7981,16173,24153,32345,40326,48518,56499,64479]],(-24),96824,2^60⟩ ⟨dn16,true,#[#[0,280670,241521,258055,255139,261124,243795,284081,311726],#[0,40960,80601,121561,162521,190165,231125,272085,311726],#[0,40960,80601,121561,165863,190165,231125,272085,311726]],(-38),697179,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,50831,35,(-16),216,165,182,52486,584408],#[0,17,181,198,216,165,396,346,12679],#[0,(-51),36226,(-16),9547,206,36012,132,145821],#[0,16217,181,198,216,4399,20783,16653,363]],(-32),511,2^60⟩ ⟨dn17,true,#[#[0,52656,963,1197,1858,1840,2143,53835,599295],#[0,302,285,946,1180,944,3001,1839,49603],#[0,554,1500,1197,10829,1840,2143,1839,160065],#[0,1437,963,659,26973,1876,29007,2517,2500]],(-32),4640,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-1950),(-20793),(-11835),18379,(-6301),(-13672),627,6771],#[0,14299,20443,14299,234454,21420,27564,21420,6771]],(-16),6771,2^60⟩ ⟨dn18,true,#[#[0,812,(-24576),(-18237),16834,(-17019),(-8515),(-2371),(-2078)],#[0,148600,14648,9722,16061,22205,17502,(-2371),(-8515)]],(-14),(-2371),2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,19560,(-75),1339,148,1413,73,21215,495793],#[0,1117,(-75),1339,148,1413,73,1484,295],#[0,(-1192),14181,(-1267),16488,(-1044),14114,(-1119),103460],#[0,1412,5593,1337,2971,1559,11044,1484,293]],(-32),290,2^60⟩ ⟨dn19,true,#[#[0,20347,(-1),1698,752,2341,1286,21527,509642],#[0,1480,534,3894,1287,5290,1286,2985,10333],#[0,(-1482),14217,(-948),752,(-195),16147,(-196),100686],#[0,3918,3683,1698,752,2451,20636,2985,1503]],(-32),2787,2^60⟩
def bank20 : Tariff := .one ⟨#[39,59,79],(-6),(-8)⟩ 19
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,32168,47499,82088,83813,98716,47285,31847,1359],#[0,33620,46035,212211,90061,230872,61326,31847,7607],#[0,35254,44153,77773,130483,92517,47285,31847,7607]],(-24),91420,2^60⟩ ⟨dn21,true,#[#[0,43413,58958,95139,87720,97392,59601,44378,17089],#[0,139833,38568,210078,301870,75432,61838,26524,10693],#[0,54323,42757,77341,124896,78950,59601,52315,10693]],(-24),98413,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,27212,53180,63420,53572,27213,10242,4628],#[0,32515,95197,48405,59734,53032,95197,32515,(-147)],#[0,25969,42940,221593,311982,73660,52474,25821,4628]],(-24),63273,2^60⟩ ⟨dn22,true,#[#[0,10240,27533,55043,80948,55647,28820,12170,34408],#[0,45096,93036,47721,62783,49653,107778,45096,776],#[0,189848,40567,50807,313493,50807,39413,22763,3862]],(-24),61823,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,34080,330,(-2874),6102,(-2693),478,35736,553322],#[0,(-8795),181,(-3024),(-5266),(-2693),182,(-8290),223470],#[0,(-8472),720,(-3024),(-5266),(-2666),506,(-8290),137239]],(-24),(-10984),2^60⟩ ⟨dn23,true,#[#[0,35400,643,(-2276),7238,(-1633),1823,36579,567702],#[0,(-8871),643,(-2276),(-4772),(-1311),1930,(-7048),237355],#[0,(-8469),29207,(-2276),(-4772),(-1633),29850,(-7048),150696]],(-24),(-8681),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,2262,29479,7270,23030,7735,29626,3695,105500],#[0,16441,19588,27343,49982,24357,24175,23769,15460],#[0,5323,(-2986),10331,12592,48620,3877,20317,5022]],(-24),28052,2^60⟩ ⟨dn25,true,#[#[0,15837,42127,20767,37312,21089,43414,16830,131887],#[0,16545,13219,21474,51420,23056,31001,18797,2574],#[0,26747,1581,48549,96984,37475,8885,18797,2574]],(-24),39885,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,49153,85277,78864,66576,49154,12290,4628],#[0,68743,84017,61801,81321,66427,54139,17275,(-147)],#[0,17424,54288,350264,78864,346842,54139,17275,4628]],(-24),78717,2^60⟩ ⟨dn26,true,#[#[0,12288,49474,95812,80361,64203,50761,14218,3862],#[0,11965,81856,61117,84371,63049,99344,14218,776],#[0,15051,85077,64203,76491,64203,50761,14218,3862]],(-24),77267,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,34998,54660,55344,59843,71066,52634,31959,(-4198)],#[0,4499,13498,186753,59843,192901,13498,(-15422),(-4198)],#[0,34998,54660,55344,59843,71066,52634,31959,(-4198)]],(-24),55644,2^60⟩ ⟨dn27,true,#[#[0,31620,51949,68771,65561,71024,52592,32584,14171],#[0,(-3209),15510,195948,278042,184683,28717,8709,14171],#[0,31620,51949,68771,65561,71024,52592,32584,14171]],(-24),79732,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-5252),(-20905),(-33193),(-64834),(-27970),(-15682),1039,13327],#[0,16721,29009,149235,233552,166271,34232,21944,13327]],(-16),13327,2^60⟩ ⟨dn28,true,#[#[0,2067,(-30310),(-24723),15692,(-16914),(-4626),8578,20866],#[0,13203,25491,37779,221447,150104,51176,38888,20866]],(-16),20865,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,80864,1288,(-27384),(-23556),(-27203),1436,82520,671786],#[0,81084,109902,146586,134747,146917,109903,82520,385029]],(-16),111191,2^60⟩ ⟨dn29,true,#[#[0,80864,0,(-28387),(-23739),(-27744),1180,82044,684847],#[0,80864,109788,146260,134455,147225,111075,82044,398127]],(-16),110716,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,59992,896,(-29824),(-21900),(-29643),1044,61648,622242],#[0,60604,91470,122010,114267,122341,91471,61648,335877]],(-16),92367,2^60⟩ ⟨dn31,true,#[#[0,60384,0,(-30435),(-21691),(-29792),1180,61564,635695],#[0,60384,91356,122076,113975,123041,92643,61564,348975]],(-16),92284,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-10601),(-6748),(-38223),(-54607),(-38434),(-49672),(-66056),(-76657)],#[0,(-10601),(-26985),(-38223),(-13569),(-38434),(-40983),(-66056),(-76657)]],(-16),(-76657),2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-65536),(-114378),(-127419),(-179914),(-196298),(-245140),(-294292)],#[0,(-16384),(-65536),(-114378),(-130762),(-179914),(-196298),(-245140),(-294292)]],(-16),(-294292),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-40960),(-88006),(-93115),(-83487),(-41174),(-20949),(-469)],#[0,20480,67658,83018,92647,243253,67057,20011,(-469)]],(-16),(-469),2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-40746),(-88153),(-89208),(-85901),(-40103),(-20558),2062],#[0,20480,65343,255192,89131,256409,82558,20402,(-78)]],(-16),(-78),2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-32562),(-17388),(-24141),(-16889),(-32629),(-16599),(-215)],#[0,16384,74659,16675,23926,17174,54205,16169,(-215)]],(-16),(-215),2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-31775),(-16892),(-508),(-15534),(-31918),(-15534),850],#[0,16384,59383,16384,1358,17742,32625,17234,850]],(-16),850,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-28658),(-81594),(-72314),(-76968),(-23353),(-24723),(-147)],#[0,24576,175312,433923,548530,443641,194115,24429,(-147)]],(-16),(-147),2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-30819),(-82278),(-69264),(-80346),(-13331),(-25618),776],#[0,24576,54729,424833,546411,436597,56660,23534,(-1042)]],(-16),(-1042),2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,1288,2702,(-15005),2776,1436,38519,513097],#[0,37083,74094,85844,90388,86174,74095,38519,226341]],(-16),75383,2^60⟩ ⟨dn37,true,#[#[0,36864,0,1699,(-15188),2343,1287,38044,526159],#[0,36864,73621,85517,90096,86482,74908,38044,239439]],(-16),74908,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-37225),(-23778),(-37223),(-12386),(-37223),(-18576),(-144)],#[0,18647,37079,18647,37079,23634,37080,18648,(-144)]],(-16),(-145),2^60⟩ ⟨dn38,true,#[#[0,(-18432),(-36864),(-18432),(-32888),(-16610),(-35042),(-16076),2356],#[0,18966,37398,18966,43488,20788,39220,20788,2356]],(-16),2356,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-97163),(-106015),(-81439),(-56863),(-25045),(-469)],#[0,31818,56394,80970,105546,96694,72118,24107,(-469)]],(-16),(-469),2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-122880),(-147534),(-122958),(-98382),(-24654),(-78)],#[0,73728,98304,122880,469139,369636,98226,24498,(-78)]],(-16),(-78),2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[468417,632257,692148,850954,743080,1221887,753320,1227688,1097609,1387805,773800,2587024,786852,1392896,1714054,2062622,744707,2375982,786059,2503244,1755358,1489496,751770,3609945,1284442,1621416,1829692,2417269,675417,4018605,693457,2291938,1709502,1351372,1959036,9395200,787423,1505328,1887064,9241600,468417,3555996,468417,2123852,2684002,1065414,468417,9446400,753320,2370378,1200190,2277946,468417,3536636,1371207,3293752,1278824,1202360,468417,14712832,468417,1198264,2685477,2291938,1399265,3778039,468417,2024011,1208775,4259427,468417,14123008,468417,1261456,2811066,2236527,1397831,4184624,468417,13139968,1829692],#[0,0,3312884,2466420,2214862,2469639,3332946,5001061,0,5004100,2763550,1489366,838286,644302,839642,1491941,2766371,0,3313905,1488796,467242,(-1075),(-136641),(-432),468529,1492658,3331037,2465393,837535,(-1360),(-302529),(-385473),(-302529),(-73),839788,2471322,2209533,644485,(-136641),(-385473),(-468417),(-385473),(-136641),645665,2230486,2470168,837939,(-1179),(-302529),(-385473),(-302529),1,840327,2488204,3319504,1489092,467390,(-928),(-136567),(-284),468677,1492953,3336637,4990892,2763845,1489810,839011,645958,839977,1492384,2766665,5002682,0,0,3334661,2466865,2217241,2470085,3356508,4998558,7539653],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2416666435922522510721023,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306033621 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 31080 0 143 142 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 75600 135240 100 98 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 0 270480 63 62 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 31080 270480 55 56 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-837480) 435120 44 42 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 31080 270480 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 411600 270480 28 27 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 31080 270480 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
private theorem pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
private theorem pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
private theorem pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
theorem band3 : paidDivisorPage chart freeChairs 3=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
private theorem pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
private theorem pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
private theorem pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
theorem band4 : paidDivisorPage chart freeChairs 4=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
private theorem pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
private theorem pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
private theorem pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
theorem band5 : paidDivisorPage chart freeChairs 5=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
private theorem pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
private theorem pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
private theorem pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
theorem band6 : paidDivisorPage chart freeChairs 6=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
private theorem pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
private theorem pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
private theorem pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
theorem band7 : paidDivisorPage chart freeChairs 7=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
private theorem pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
private theorem pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
private theorem pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
theorem band8 : paidDivisorPage chart freeChairs 8=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
private theorem pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
private theorem pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
private theorem pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
private theorem pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
theorem band9 : paidDivisorPage chart freeChairs 9=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
open Finset PublicNineGrid
theorem menus : decide chart.exactMenu=true := by
 apply decide_eq_true
 have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
  fin_cases j
  · exact menu0 k
  · exact menu1 k
  · exact menu2 k
  · exact menu3 k
  · exact menu4 k
  · exact menu5 k
  · exact menu6 k
  · exact menu7 k
  · exact menu8 k
 intro i
 let j:Fin 9 := ⟨i.val/9,by omega⟩
 let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
 exact e ▸ test j k
theorem allBills : allPayments chart freeChairs := by
 constructor
 · intro j
   fin_cases j
   · exact row0
   · exact row1
   · exact row2
   · exact row3
   · exact row4
   · exact row5
   · exact row6
   · exact row7
   · exact row8
 · intro j
   fin_cases j
   · exact band0
   · exact band1
   · exact band2
   · exact band3
   · exact band4
   · exact band5
   · exact band6
   · exact band7
   · exact band8
   · exact band9
theorem genuinePhysicalCeiling(q:Board)(h36:q 35=73)(h40:q 39=17)(h48:q 47=1)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(admissible:q 19 ∉ ({62,70}:Finset Cell)): DelacorteNinePhysical.physical q≤298860:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h36
  · exact h40
  · exact h48
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298860 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=19 → v ∉ ({62,70}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarOriginalSixMarksFortyAt17AndTwentyOutside62And70
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
def frame : Frame := ⟨{19,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 2403679928094630986252028
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,21,23,25,27,29,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[19,35,39,47,59,71,79],#[33,0,33,1,33,2,33,3,33,4,33,5,33,6,33,7,33,8,33,33,33,9,33,10,33,11,33,12,33,13,33,14,33,15,33,33,33,16,33,33,33,17,33,18,33,19,33,33,33,20,33,21,33,22,33,23,33,24,33,33,33,25,33,26,33,27,33,28,33,29,33,33,33,30,33,31,33,32,33,33,33]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-274),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-268),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,29,32,38,41,44,50,53,56,62,65,68,74,77,80],#[35,47,59,71],#[23,23,0,23,23,1,23,23,2,23,23,3,23,23,4,23,23,5,23,23,6,23,23,7,23,23,8,23,23,9,23,23,10,23,23,23,23,23,11,23,23,12,23,23,13,23,23,23,23,23,14,23,23,15,23,23,16,23,23,23,23,23,17,23,23,18,23,23,19,23,23,23,23,23,20,23,23,21,23,23,22]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)]],(-200),(-208),2^60⟩ ⟨dn3,true,#[#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)]],(-196),(-156),2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,23,27,31,43,51,55,63,67,75],#[19,35,39,47,59,71,79],#[13,13,13,0,13,13,13,1,13,13,13,2,13,13,13,3,13,13,13,13,13,13,13,4,13,13,13,5,13,13,13,6,13,13,13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,8,13,13,13,9,13,13,13,13,13,13,13,10,13,13,13,11,13,13,13,13,13,13,13,12,13,13,13,13,13]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92],#[(-92),(-69),(-46),(-23),0,23,46,69,92]],(-114),115,2^60⟩ ⟨dn4,true,#[#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388],#[(-388),(-291),(-194),(-97),0,97,194,291,388]],(-108),194,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,29,34,44,49,54,64,69,74],#[19,39,59,79],#[12,12,12,12,0,12,12,12,12,1,12,12,12,12,2,12,12,12,12,12,12,12,12,12,3,12,12,12,12,4,12,12,12,12,5,12,12,12,12,12,12,12,12,12,6,12,12,12,12,7,12,12,12,12,8,12,12,12,12,12,12,12,12,12,9,12,12,12,12,10,12,12,12,12,11,12,12,12,12,12,12]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)],#[296,222,148,74,0,(-74),(-148),(-222),(-296)]],(-98),(-74),2^60⟩ ⟨dn5,true,#[#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)],#[1076,807,538,269,0,(-269),(-538),(-807),(-1076)]],(-96),0,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,29,41,53,65,77],#[35,47,59,71],#[9,9,9,9,9,0,9,9,9,9,9,1,9,9,9,9,9,2,9,9,9,9,9,3,9,9,9,9,9,4,9,9,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8,9,9,9]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)],#[8068,6051,4034,2017,0,(-2017),(-4034),(-6051),(-8068)]],(-88),(-16136),2^60⟩ ⟨dn6,true,#[#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452],#[(-452),(-339),(-226),(-113),0,113,226,339,452]],(-84),678,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)]],(-88),0,2^60⟩ ⟨dn7,true,#[#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,6532,14431,4723,17215,4765,14431,7943,161743],#[0,7899,27822,3469,3130,4765,6309,37764,9488],#[0,1084945,942437,4723,6358,7811,9446,113712,9488],#[0,1635,3179,4723,6358,7811,9446,9826,9488],#[0,1635,3088,4723,6267,7811,9446,9107,9488],#[0,1635,3179,4723,38263,7811,16429,9826,9488]],(-62),36316,2^60⟩ ⟨dn8,true,#[#[0,(-12288),18890,(-15795),(-32843),(-14055),18890,(-12844),127129],#[0,(-4133),(-16421),108255,(-32843),(-36976),(-30557),(-33166),(-65686)],#[0,131204,(-16421),97188,(-24688),(-36976),(-41110),(-53398),(-57531)],#[0,(-4133),(-16421),(-20555),(-24688),(-36976),(-41110),(-53398),(-57531)],#[0,(-4133),(-16421),(-20555),(-24688),(-36976),(-41110),(-53398),(-57531)],#[0,(-4133),(-16421),(-20555),(-20724),(-36976),(-41110),(-53398),(-57531)]],(-46),(-184807),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468],#[(-10468),(-7851),(-5234),(-2617),0,2617,5234,7851,10468]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828],#[(-6828),(-5121),(-3414),(-1707),0,1707,3414,5121,6828]],(-54),(-1707),2^60⟩
def dn10 : Donors := ⟨#[9,29,49,69],#[19,39,59,79],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-9316),(-12556),1244,26097,1480,(-12658),(-9177),2377],#[0,(-4096),193951,313970,5973,(-3342),(-7438),(-15160),(-24476)],#[0,(-4096),(-13412),(-21133),(-17995),(-21236),(-17140),(-20380),(-16587)],#[0,(-4096),158547,(-3240),(-102),(-3342),166171,(-15160),(-24476)]],(-34),(-58268),2^60⟩ ⟨dn10,true,#[#[0,(-8055),(-11244),3103,30558,3816,(-10167),(-6634),23357],#[0,493372,907,346619,344,(-3752),(-11808),(-7712),(-10730)],#[0,(-3189),(-7285),(-15340),(-11808),(-15904),(-11808),(-14826),(-10730)],#[0,371940,1077,5173,1984,4610,1421,(-2675),(-10730)]],(-32),(-33783),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)],#[104,78,52,26,0,(-26),(-52),(-78),(-104)]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104],#[(-104),(-78),(-52),(-26),0,26,52,78,104]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,254203,267409,210566,243763,225280,348475,266010,262144],#[0,61440,114688,1037189,995023,786671,543429,258048,262144]],(-32),524288,2^60⟩ ⟨dn12,true,#[#[0,201808,226867,180733,196861,184320,253376,200704,222170],#[0,45056,81920,110592,322324,281111,198653,168922,222170]],(-28),369626,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,20215,46,5879,93,5828,139,20241,488635],#[0,23,46,70,93,38953,139,162,185],#[0,23,14504,70,93,28431,26861,162,185],#[0,51018,46,70,93,116,139,48863,185],#[0,23,46,14041,43015,14277,139,162,10211],#[0,23,46,12334,425870,116,139,162,185]],(-48),554,2^60⟩ ⟨dn13,true,#[#[0,21889,1228,7356,1766,7305,1616,21915,506049],#[0,958,15064,34606,1766,2036,1616,2574,2843],#[0,(-420),13402,808,1077,23562,1616,1196,11578],#[0,958,1228,1497,1766,1346,1616,8425,2843],#[0,269,539,14886,43846,15599,1616,1885,27562],#[0,(-420),82286,808,425600,325408,1616,1196,1465]],(-48),5773,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-5951),193,14088,5107,14227,40,(-6104),3896],#[0,1077,7221,9800,79931,6184,40,(-6104),(-5028)],#[0,2334,8478,11058,259648,194303,40,(-6104),(-1029)],#[0,8550,8724,11058,12135,6184,40,(-6104),(-3525)],#[0,(-6144),0,408043,514570,5991,40,(-6104),(-12248)]],(-40),(-12170),2^60⟩ ⟨dn14,true,#[#[0,(-6144),0,14104,42820,14329,102,(-6042),57349],#[0,40644,12390,63374,71923,6246,102,(-6042),(-12186)],#[0,6246,12390,169557,243152,6246,102,(-6042),(-12186)],#[0,111361,12390,18534,12390,6246,102,(-6042),(-10140)],#[0,6246,12390,398617,522635,6246,102,(-6042),(-12186)]],(-40),(-11982),2^60⟩
def dn15 : Donors := ⟨#[14,29,44,74],#[59],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,9735,9812,10085,14740,20961,10007,10027,2582],#[0,379787,5880,9339,367014,210488,471911,10027,1835],#[0,25437,8114,32749,90083,38391,10007,10027,4860],#[0,4654,8904,8826,17018,33312,9593,1401,4860]],(-40),21434,2^60⟩ ⟨dn15,true,#[#[0,26435,26759,30070,20053,34615,27938,28204,24414],#[0,4611,238621,27364,406518,250983,17164,110864,29967],#[0,46705,7250,45904,89476,47035,27938,35527,24414],#[0,36525,7885,16077,91725,19746,27938,24148,25049]],(-40),69516,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,73555,15110,18800,25718,28134,36326,43244,46934],#[0,6918,15110,17526,25718,28134,36326,43244,45660],#[0,6918,15110,17526,25718,28134,36326,43244,45660]],(-24),71378,2^60⟩ ⟨dn16,true,#[#[0,262068,235811,122880,255617,271873,249559,290519,331479],#[0,40960,81920,122880,167639,208599,249559,290519,331479],#[0,40960,81920,122880,163840,208599,249559,290519,331479]],(-38),736686,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,46925,46,(-28),93,(-79),(-56),46950,572689],#[0,23,46,69,93,(-79),41,(-33),(-10)],#[0,(-74),36604,(-28),10465,111,36799,(-130),149088],#[0,120,34490,69,19003,4285,34393,7230,(-10)]],(-32),(-117),2^60⟩ ⟨dn17,true,#[#[0,47313,281,206,481,155,179,47339,588817],#[0,23,3726,1518,27778,(-54),220,202,194],#[0,(-49),183,206,199,431,673,129,154561],#[0,274,33246,248,481,504,455,453,404]],(-32),555,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-229),(-20003),(-8719),23012,808,(-10341),(-3986),2158],#[0,6355,12499,6355,4733,16018,41510,16018,2158]],(-16),2158,2^60⟩ ⟨dn18,true,#[#[0,13259,(-23542),(-12011),16843,(-11643),(-6354),(-210),(-6354)],#[0,6144,15463,5657,232798,167447,17188,(-210),(-6354)]],(-14),(-210),2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,20334,(-46),5786,93,5735,46,20359,488754],#[0,5499,(-46),7368,93,5731,46,5684,185],#[0,(-5519),11184,(-5565),13120,(-5426),11081,(-5473),88570],#[0,5638,784,5591,3943,5731,13146,5684,165]],(-32),164,2^60⟩ ⟨dn19,true,#[#[0,20359,(-209),5918,118,5868,179,20385,504519],#[0,5750,61,6077,388,9199,179,5928,506],#[0,(-5959),10620,(-5898),118,(-5571),10723,(-5780),91308],#[0,8844,(-209),5540,10156,8469,179,5928,(-31)]],(-32),(-62),2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-2),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,23705,60620,94171,86414,104949,60620,23705,2192],#[0,18443,71287,245747,89602,77314,99958,18937,5379],#[0,39407,58870,77314,132550,82858,60569,23705,5379]],(-24),91793,2^60⟩ ⟨dn21,true,#[#[0,40159,77125,102404,90095,106461,77330,40466,11298],#[0,195456,62015,88974,101262,256117,98419,22942,22465],#[0,79201,56708,88974,130254,89618,77330,66560,22465]],(-24),112560,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,6908,37577,63810,82630,63949,37474,6754,11752],#[0,49323,101060,64594,71502,69098,113031,49030,1802],#[0,26234,81474,271630,349218,276387,97106,28138,4350]],(-24),75852,2^60⟩ ⟨dn22,true,#[#[0,10240,40909,67250,76341,67373,40807,10087,20999],#[0,46292,99709,62590,74683,66300,109632,45557,46],#[0,239148,76290,264461,350362,66300,96247,25340,3557]],(-24),76387,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,30015,88,(-3319),5490,(-3468),(-14),30040,541443],#[0,(-8957),(-149),(-3556),(-5376),(-3468),(-56),(-8932),215751],#[0,(-8876),28370,(-3556),8985,(-3417),28565,(-8932),115659]],(-24),(-12400),2^60⟩ ⟨dn23,true,#[#[0,30280,225,(-3280),5754,(-3331),26,30305,557448],#[0,(-8932),(-51),(-3556),(-5351),(-3147),337,(-8906),231516],#[0,(-9085),(-51),(-3556),8776,(-3331),439,(-8906),131190]],(-24),(-12238),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,5184,31278,8433,25119,8670,31370,7180,102913],#[0,18991,11673,32153,52379,36903,27660,35413,18964],#[0,31867,4749,50513,108415,36903,16423,35413,18964]],(-24),44082,2^60⟩ ⟨dn25,true,#[#[0,13330,37837,15418,32324,17891,38914,14970,126638],#[0,16906,4835,25315,50652,30372,34797,27452,13911],#[0,16014,5057,55657,31432,56533,10546,27452,13018]],(-24),45342,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,48119,93252,71876,60110,47822,11842,1597],#[0,11469,71526,59588,74639,63994,83303,13178,1412],#[0,12103,129962,353584,71876,61446,49158,13178,1412]],(-24),73288,2^60⟩ ⟨dn26,true,#[#[0,12660,34485,61596,73884,98121,47933,11069,2693],#[0,21825,69096,56310,76352,60221,92683,11069,(-2593)],#[0,349552,48936,61596,73884,61596,172368,11069,2693]],(-24),71290,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,33207,83412,85585,77645,91078,72646,17350,(-18950)],#[0,(-7940),42261,231822,314227,226232,22913,(-32383),(-18950)],#[0,33207,83217,85585,77645,91078,72646,17350,(-18950)]],(-24),58695,2^60⟩ ⟨dn27,true,#[#[0,30778,81750,92864,84968,93458,75026,20496,(-6245)],#[0,193826,35758,227958,84968,66536,51221,(-14735),(-6245)],#[0,30778,81750,92864,84968,93458,75026,20691,(-6245)]],(-24),78723,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-2096),(-14384),(-26672),(-49238),(-12374),25571,4793,17081],#[0,12288,17167,161053,226779,167342,31465,19177,17081]],(-16),17081,2^60⟩ ⟨dn28,true,#[#[0,12288,0,(-36864),(-12787),24077,36365,55838,68126],#[0,19473,31761,155760,239623,188282,92814,55838,68126]],(-16),68126,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,76231,26,(-28595),(-24778),(-28646),26,76257,659339],#[0,76231,104903,141767,129707,141855,104996,76257,372619]],(-16),104929,2^60⟩ ⟨dn29,true,#[#[0,76231,26,(-28595),(-24778),(-28646),26,76257,675079],#[0,76231,104903,141742,129707,142151,105291,76257,388359]],(-16),104929,2^60⟩
def bank30 : Tariff := .one ⟨#[59],(-8),(-8)⟩ 29
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,55726,0,(-30669),(-22756),(-30720),0,55751,610161],#[0,55751,86471,117191,109227,117279,86564,55751,323467]],(-16),86471,2^60⟩ ⟨dn31,true,#[#[0,55751,0,(-30643),(-22730),(-30694),26,55777,625927],#[0,55751,86471,117191,109227,117575,86859,55777,339207]],(-16),86497,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-4294),(-15477),(-25242),(-9721),(-28309),(-31091),(-49257),(-53551)],#[0,(-4294),(-15477),(-25242),(-41626),(-28309),(-38074),(-49257),(-53551)]],(-16),(-53551),2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-63936),(-100992),(-117210),(-166528),(-182912),(-219967),(-267519)],#[0,(-16384),(-63936),(-100992),(-117376),(-166528),(-182912),(-219967),(-267519)]],(-16),(-267520),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-40960),(-91097),(-100525),(-86496),(-41155),(-20480),2192],#[0,20675,66016,86496,100525,91097,70617,20480,0]],(-16),0,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-41155),(-92881),(-97048),(-88925),(-41155),(-23187),1026],#[0,20480,65738,86218,94341,288109,69693,17967,(-2707)]],(-16),(-2708),2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-38140),(-24218),(-7834),(-23982),(-38340),(-14777),1792],#[0,30918,39947,25589,9441,25825,39747,23363,1607]],(-16),1607,2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-43601),(-27217),(-31502),(-23712),(-40096),(-16537),21345],#[0,29538,39943,23559,31349,27064,72346,28778,(-153)]],(-16),(-153),2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-42638),(-85150),(-80193),(-80452),(-30277),(-24284),2582],#[0,24576,56169,80745,80486,487598,60867,24868,292]],(-16),292,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-43350),(-86196),(-75733),(-81651),(-17809),(-25515),3384],#[0,24576,200537,80712,74794,478191,238022,23637,(-939)]],(-16),(-939),2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,5833,(-16156),5782,93,36890,505284],#[0,36864,73661,85586,89910,85674,73754,36890,218564]],(-16),73754,2^60⟩ ⟨dn37,true,#[#[0,36864,0,6128,(-16156),6077,388,36890,521024],#[0,36864,73366,85561,89910,85970,73754,36890,234304]],(-16),73754,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-16343),(-34775),(-22858),(-35267),(-10544),(-35267),(-16835),1597],#[0,18432,36864,18432,36864,24455,36372,17940,1597]],(-16),1597,2^60⟩ ⟨dn38,true,#[#[0,(-16068),(-34500),(-17018),(-31881),(-16186),(-34618),(-16441),6698],#[0,18432,36609,18177,33872,19009,60195,18059,1991]],(-16),1991,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-95770),(-88828),(-113404),(-49444),(-24868),1802],#[0,24576,88536,113112,88536,426051,189378,24284,(-292)]],(-16),(-292),2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-91960),(-86132),(-110708),(-12901),(-28746),(-4170)],#[0,24576,81962,408609,81962,87791,63215,20406,(-4170)]],(-16),(-4170),2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[165888,329728,388816,552518,440455,927228,450256,913519,806040,1079308,470838,2284031,488496,1093284,1429353,1719175,440192,2083780,486966,5918720,1466432,1200197,446988,3303606,985003,1320711,1549038,2166426,370512,3519578,388918,1991605,1410361,1044728,1661248,9395200,487222,1213568,1586093,9241600,165888,3301682,165888,1844042,2396259,765550,165888,9446400,450256,2070635,900943,1978446,165888,3264463,1073270,3000965,971416,893636,165888,14712832,165888,889540,2404984,1991605,1100430,3533043,165888,1735550,908859,4007562,165888,14123008,165888,961929,2536740,1944521,1099260,3931828,165888,13139968,1549038],#[0,0,3600717,2761928,2506880,2765883,3625079,5248479,0,5249858,3064677,1789602,1137054,943535,1137228,1789600,3061969,0,3601817,1789743,766156,302462,165888,302410,766543,1789549,3637524,2763556,1136844,302558,0,(-82944),0,302360,1136868,2764582,2503198,943535,165888,(-82944),(-165888),(-82944),165888,943560,2524400,2768053,1136931,302410,0,(-82944),0,302308,1136956,2775256,3613776,1789343,766247,302359,165888,302308,766635,1789343,0,5238522,3064366,1789291,1136843,943560,1138777,1789292,3061659,5240271,0,0,3623736,2763706,2508659,2767661,3650977,5236278,7759819],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[2,3,5,6,10,15,30],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,602101726565879764746239,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305844861 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 137 134 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-21840) (-21840) 100 98 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 19320 81480 57 54 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ (-62160) (-225960) 49 48 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-1694280) 94920 44 42 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ (-21840) (-21840) 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 2198280 1433880 28 27 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ (-21840) 21840 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
private theorem pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
private theorem pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
private theorem pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
theorem band3 : paidDivisorPage chart freeChairs 3=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
private theorem pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
private theorem pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
private theorem pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
theorem band4 : paidDivisorPage chart freeChairs 4=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
private theorem pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
private theorem pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
private theorem pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
theorem band5 : paidDivisorPage chart freeChairs 5=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section

end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
private theorem pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
private theorem pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
private theorem pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
theorem band6 : paidDivisorPage chart freeChairs 6=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
private theorem pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
private theorem pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
private theorem pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
theorem band7 : paidDivisorPage chart freeChairs 7=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
private theorem pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
private theorem pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
private theorem pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
theorem band8 : paidDivisorPage chart freeChairs 8=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
private theorem pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
private theorem pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
private theorem pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
private theorem pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
theorem band9 : paidDivisorPage chart freeChairs 9=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
open Finset PublicNineGrid
theorem menus : decide chart.exactMenu=true := by
 apply decide_eq_true
 have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
  fin_cases j
  · exact menu0 k
  · exact menu1 k
  · exact menu2 k
  · exact menu3 k
  · exact menu4 k
  · exact menu5 k
  · exact menu6 k
  · exact menu7 k
  · exact menu8 k
 intro i
 let j:Fin 9 := ⟨i.val/9,by omega⟩
 let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
 exact e ▸ test j k
theorem allBills : allPayments chart freeChairs := by
 constructor
 · intro j
   fin_cases j
   · exact row0
   · exact row1
   · exact row2
   · exact row3
   · exact row4
   · exact row5
   · exact row6
   · exact row7
   · exact row8
 · intro j
   fin_cases j
   · exact band0
   · exact band1
   · exact band2
   · exact band3
   · exact band4
   · exact band5
   · exact band6
   · exact band7
   · exact band8
   · exact band9
theorem genuinePhysicalCeiling(q:Board)(h20:q 19=62)(h36:q 35=73)(h40:q 39=17)(h48:q 47=1)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72)(admissible:q 29 ∉ ({71,79,80}:Finset Cell)): DelacorteNinePhysical.physical q≤298676:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({19,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h20
  · exact h36
  · exact h40
  · exact h48
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298676 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=29 → v ∉ ({71,79,80}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.FarSixMarksForty17Twenty62WithThirtyOutsideThree
end

section
namespace RealPrintedTwentyAndThirtyRemainingFarGrid
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical ElevenPhysicalPinsNearBoard.RealNineGridDual ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
theorem actualRoom : H1 :=by
 intro q a b c _flat x y z high
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 have highReal : 298864<physical w:=real.symm ▸ high
 constructor
 · by_contra hn
   have bnd:=FarOriginalSixMarksFortyAt17AndTwentyOutside62And70.genuinePhysicalCeiling w x y z ra rb rc hn
   omega
 · intro ht
   by_contra hn
   have bnd:=FarSixMarksForty17Twenty62WithThirtyOutsideThree.genuinePhysicalCeiling w ht x y z ra rb rc hn
   omega
end RealPrintedTwentyAndThirtyRemainingFarGrid
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := RealPrintedTwentyAndThirtyRemainingFarGrid.actualRoom
