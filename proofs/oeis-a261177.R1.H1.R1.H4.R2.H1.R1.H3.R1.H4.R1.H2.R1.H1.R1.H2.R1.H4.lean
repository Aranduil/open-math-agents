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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual
open Finset
/-- Each overlapping divisor may make its own seat-dependent transfer at a printed label.
These transfers cancel against the same eighty-one physical owner accounts once, without
a disjointness assumption between the donor sets of different divisors. -/
theorem wholeOriginalSpatialInvoice(q:Board)(sc:ℤ)(w g:Wage)(ro co:Cell→ℤ)(lo:ℕ→ℤ)
 (rowLoss:Cell→ℤ)(bankLoss:ℕ→ℤ)
 (hrow:∀i,rowLoss i+prize sc w i (q i)≤ro i+co (q i)+(∑d∈Icc 1 40,g d i (q i)))
 (hbank:∀d∈Icc 1 40,lo d+bankLoss d+(∑i,g d i (q i))≤bank sc w q d):
 sc*original q+(∑i,rowLoss i)+(∑d∈Icc 1 40,bankLoss d)≤(∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,lo d):=by
 have r:=Finset.sum_le_sum (s:=(univ:Finset Cell)) (fun i _=>hrow i)
 have b:=Finset.sum_le_sum (s:=Icc 1 40) hbank
 simp only [Finset.sum_add_distrib,Equiv.sum_comp q co] at r b
 have flip:(∑i:Cell,∑d∈Icc 1 40,g d i (q i))=∑d∈Icc 1 40,∑i:Cell,g d i (q i):=Finset.sum_comm
 rw [flip] at r
 rw [exactPayroll q sc w]
 omega
theorem oneCompulsoryOriginalChairPaysJointDividendLosses(q:Board)(sc:ℤ)(w g:Wage)(ro co:Cell→ℤ)(lo:ℕ→ℤ)
 (i:Cell)(miss:ℤ)(loss:ℕ→ℤ)
 (hrow:∀j,(if j=i then miss else 0)+prize sc w j (q j)≤ro j+co (q j)+(∑d∈Icc 1 40,g d j (q j)))
 (hbank:∀d∈Icc 1 40,lo d+loss d+(∑j,g d j (q j))≤bank sc w q d):
 sc*original q+miss+(∑d∈Icc 1 40,loss d)≤(∑j,ro j)+(∑s,co s)-(∑d∈Icc 1 40,lo d):=by
 simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using
  wholeOriginalSpatialInvoice q sc w g ro co lo (fun j=>if j=i then miss else 0) loss hrow hbank
end ElevenPhysicalPinsNearBoard.RealNineGridDual
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure PlaceBill where
 pos:ℤ×ℤ
 bill:ℤ
structure Book where
 loc:Finset (ℤ×ℤ)
 cap:ℤ×ℤ→ℤ
def Book.encloses(b:Book)(st:PlaceBill):Prop:=st.pos∈b.loc ∧ st.bill≤b.cap st.pos
def shift (x y:Cell→ℤ)(p:ℤ×ℤ)(s:Cell):ℤ×ℤ:=(p.1+x s,p.2+y s)
def takeChair (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i s:Cell)(st:PlaceBill):PlaceBill:=
 ⟨shift x y st.pos s,st.bill+w i s⟩
def walk(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(q:Cell→Cell):(L:List Cell)→PlaceBill→PlaceBill
 | [],st=>st
 | i::xs,st=>walk x y w q xs (takeChair x y w i (q i) st)
def transfers(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Book):Prop:=
 ∀p∈u.loc,∀s∈S i,shift x y p s∈v.loc ∧ u.cap p+w i s≤v.cap (shift x y p s)
inductive PrefixChain(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell): List Cell→Book→Book→Prop where
 | nil (u:Book):PrefixChain x y w S [] u u
 | cons {i xs u v z}:transfers x y w S i u v → PrefixChain x y w S xs v z → PrefixChain x y w S (i::xs) u z
theorem everyRealTupleFollowsPrefixBooks {x y:Cell→ℤ}{w:Cell→Cell→ℤ}{S:Cell→Finset Cell}{L:List Cell}{u z:Book}
 (chain:PrefixChain x y w S L u z)(q:Cell→Cell)(held:∀i∈L,q i∈S i)(st:PlaceBill)(start:u.encloses st):
 z.encloses (walk x y w q L st):=by
 induction chain generalizing st with
 | nil u=>exact start
 | @cons i xs u v z edge next ih=>
  have h:=edge st.pos start.1 (q i) (held i (by simp))
  have entered:v.encloses (takeChair x y w i (q i) st):=
   ⟨h.1,(add_le_add_left start.2 (w i (q i))).trans h.2⟩
  apply ih (fun a ha=>held a (by simp [ha])) _ entered
theorem trueEnd(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(q:Cell→Cell)(L:List Cell)(st:PlaceBill):
 (walk x y w q L st).pos.1=st.pos.1+(L.map (fun i=>x (q i))).sum ∧
 (walk x y w q L st).pos.2=st.pos.2+(L.map (fun i=>y (q i))).sum ∧
 (walk x y w q L st).bill=st.bill+(L.map (fun i=>w i (q i))).sum:=by
 induction L generalizing st with
 | nil=>simp [walk]
 | cons i xs ih=>
  have h:=ih (takeChair x y w i (q i) st)
  simpa only [walk,takeChair,shift,List.map_cons,List.sum_cons,add_assoc] using h
theorem genuineTwoDimensionalDividend {x y:Cell→ℤ}{w:Cell→Cell→ℤ}{S:Cell→Finset Cell}{L:List Cell}{u z:Book}
 (chain:PrefixChain x y w S L u z)(q:Cell→Cell)(held:∀i∈L,q i∈S i)(offset:ℤ×ℤ)
 (start:u.encloses ⟨offset,0⟩)(k m:ℤ)(last:∀p∈z.loc,k+z.cap p ≤ m *(p.1^2+p.2^2)):
 k+(L.map (fun i=>w i (q i))).sum≤
 m*((offset.1+(L.map (fun i=>x (q i))).sum)^2+(offset.2+(L.map (fun i=>y (q i))).sum)^2):=by
 have reach:=everyRealTupleFollowsPrefixBooks chain q held ⟨offset,0⟩ start
 have paid:=(add_le_add_right reach.2 k).trans (last _ reach.1)
 have eq:=trueEnd x y w q L ⟨offset,0⟩
 rw [eq.1,eq.2.1,eq.2.2,zero_add] at paid
 exact paid
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
structure Rectangle where
 left : ℤ
 bottom : ℤ
 width : ℕ
 height : ℕ
 vals : Array ℤ
def Rectangle.pos (r:Rectangle)(j:Fin r.width)(k:Fin r.height):ℤ×ℤ :=
 (r.left+(j.val:ℤ),r.bottom+(k.val:ℤ))
def Rectangle.salary (r:Rectangle)(p:ℤ×ℤ):ℤ :=
 r.vals[(p.1-r.left).toNat*r.height+(p.2-r.bottom).toNat]?.getD 0
noncomputable def Rectangle.book (r:Rectangle):Book where
 loc := (Icc r.left (r.left+(r.width:ℤ)-1)).product (Icc r.bottom (r.bottom+(r.height:ℤ)-1))
 cap := r.salary
theorem Rectangle.represent (r:Rectangle){p:ℤ×ℤ}(hp:p∈r.book.loc):
 ∃j k,p=r.pos j k:=by
 obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=(Finset.mem_product.mp hp).imp Finset.mem_Icc.mp Finset.mem_Icc.mp
 let j:Fin r.width:=⟨(p.1-r.left).toNat,by omega⟩
 let k:Fin r.height:=⟨(p.2-r.bottom).toNat,by omega⟩
 refine ⟨j,k,Prod.ext ?_ ?_⟩ <;> dsimp [Rectangle.pos,j,k] <;> omega
def Rectangle.within (r:Rectangle)(p:ℤ×ℤ):Prop:=
 r.left≤p.1 ∧ p.1<r.left+(r.width:ℤ) ∧ r.bottom≤p.2 ∧ p.2<r.bottom+(r.height:ℤ)
instance (r:Rectangle)(p:ℤ×ℤ): Decidable (r.within p) := by unfold Rectangle.within; infer_instance
theorem Rectangle.memOfWithin (r:Rectangle){p:ℤ×ℤ}(h:r.within p):p∈r.book.loc:=by
 obtain ⟨a,b,c,d⟩:=h
 exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a,by omega⟩,Finset.mem_Icc.mpr ⟨c,by omega⟩⟩
def atEdge (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i:Cell)(u v:Rectangle)(j:Fin u.width)(k:Fin u.height)(s:Cell):Bool:=
 let p:=u.pos j k
 let next:=shift x y p s
 decide (v.within next ∧ u.salary p+w i s≤v.salary next)
theorem edgeFromEveryRow (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Rectangle)(seats:List Cell)
 (subset:∀s∈S i,s∈seats)
 (rows:∀j:Fin u.width,∀k:Fin u.height,seats.all (atEdge x y w i u v j k)=true):
 transfers x y w S i u.book v.book:=by
 intro p hp s hs
 obtain ⟨j,k,rfl⟩:=u.represent hp
 have e:=List.all_eq_true.mp (rows j k) s (subset s hs)
 have h:=of_decide_eq_true e
 exact ⟨v.memOfWithin h.1,h.2⟩
theorem lowerFromEveryRow (r:Rectangle)(K M:ℤ)
 (rows:∀j:Fin r.width,∀k:Fin r.height,K+r.salary (r.pos j k) ≤ M*((r.pos j k).1^2+(r.pos j k).2^2)):
 ∀p∈r.book.loc,K+r.book.cap p ≤ M*(p.1^2+p.2^2):=by
 intro p hp
 obtain ⟨j,k,rfl⟩:=r.represent hp
 exact rows j k
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
def frame : Frame := ⟨{19,29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,79,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1799217018287316398898940
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[19,29,35,39,47,59,71,79],#[32,0,32,1,32,2,32,3,32,4,32,5,32,6,32,7,32,8,32,32,32,9,32,10,32,11,32,12,32,32,32,13,32,14,32,32,32,15,32,32,32,16,32,17,32,18,32,32,32,19,32,20,32,21,32,22,32,23,32,32,32,24,32,25,32,26,32,27,32,28,32,32,32,29,32,30,32,31,32,32,32]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-258),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-254),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[29,35,47,59,71],#[22,22,0,22,22,1,22,22,2,22,22,3,22,22,4,22,22,5,22,22,6,22,22,7,22,22,8,22,22,22,22,22,9,22,22,22,22,22,10,22,22,11,22,22,12,22,22,22,22,22,13,22,22,14,22,22,15,22,22,22,22,22,16,22,22,17,22,22,18,22,22,22,22,22,19,22,22,20,22,22,21]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-184),0,2^60⟩ ⟨dn3,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-182),0,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,23,27,31,43,51,55,63,67,75],#[19,35,39,47,59,71,79],#[13,13,13,0,13,13,13,1,13,13,13,2,13,13,13,3,13,13,13,13,13,13,13,4,13,13,13,5,13,13,13,6,13,13,13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,8,13,13,13,9,13,13,13,13,13,13,13,10,13,13,13,11,13,13,13,13,13,13,13,12,13,13,13,13,13]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496],#[(-496),(-372),(-248),(-124),0,124,248,372,496]],(-114),620,2^60⟩ ⟨dn4,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-108),0,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-82),0,2^60⟩ ⟨dn5,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-82),0,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)],#[4700,3525,2350,1175,0,(-1175),(-2350),(-3525),(-4700)]],(-72),(-4700),2^60⟩ ⟨dn6,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-70),0,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-88),0,2^60⟩ ⟨dn7,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,15367,23435,9484,20570,9236,22939,14623,138933],#[0,1292,5388,5264,5140,9236,13332,14623,18719],#[0,1023489,865546,9484,13580,14871,322527,18843,18719],#[0,4096,8192,9484,13580,14871,18967,18843,18719],#[0,32317,5388,9484,163208,14871,18967,18843,18719],#[0,4096,8192,9484,13580,14871,18967,18843,18719]],(-62),70780,2^60⟩ ⟨dn8,true,#[#[0,(-2818),24314,(-8454),2757,(-8454),24314,(-2818),138652],#[0,(-2818),(-5636),(-8454),(-11271),(-14089),19108,(-7608),(-22543)],#[0,201097,(-5636),93606,160096,84516,(-16907),120639,(-22543)],#[0,(-2818),(-5636),(-8454),(-10698),(-14089),(-16907),(-19725),(-22543)],#[0,69590,(-5636),(-8454),(-11271),(-14089),(-16907),(-19725),(-22543)],#[0,(-2818),(-5636),(-8454),(-11271),(-14089),(-16907),(-19725),(-22543)]],(-46),(-64813),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308],#[(-4308),(-3231),(-2154),(-1077),0,1077,2154,3231,4308]],(-54),(-1077),2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-12288),(-16384),0,27595,0,(-16384),(-12288),30863],#[0,(-4096),(-11708),(-26097),(-30193),(-26097),(-22001),(-26097),(-30193)],#[0,(-4096),0,396631,0,388790,(-8192),(-20480),(-30193)]],(-18),(-42481),2^60⟩ ⟨dn10,true,#[#[0,(-4117),(-8213),8171,2361,8171,(-8213),(-4117),22665],#[0,(-4096),(-8192),(-12309),1449,(-22883),(-16405),(-12309),(-8619)],#[0,6478,10574,6478,2382,(-1714),(-8192),(-12309),(-16405)]],(-18),(-20522),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-56),0,2^60⟩ ⟨dn11,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,250365,263734,204517,237364,225280,339901,258048,264539],#[0,61440,114688,952494,907517,705725,245760,287337,264539]],(-32),526683,2^60⟩ ⟨dn12,true,#[#[0,255687,285782,225280,239420,225280,291793,258048,279426],#[0,45056,81920,110592,131970,152450,164738,226178,279426]],(-28),426882,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,19403,0,4292,0,4292,0,19403,487900],#[0,0,0,0,0,0,0,0,0],#[0,0,27041,0,0,0,37486,0,0],#[0,0,0,0,0,0,40369,0,0],#[0,0,0,16384,43979,16384,0,0,9746],#[0,0,0,0,422649,0,123713,0,0]],(-48),0,2^60⟩ ⟨dn13,true,#[#[0,19403,0,4292,0,4292,0,19403,504937],#[0,0,0,35012,0,0,0,0,0],#[0,0,24053,0,77628,0,0,0,0],#[0,54507,0,0,0,0,0,54148,0],#[0,0,0,16384,43979,16384,0,0,26782],#[0,320619,101604,0,0,270056,121607,0,0]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-3644),789,17173,44767,17173,2500,(-3644),6102],#[0,2375,6807,7856,88666,8644,15038,(-3644),(-1269)],#[0,1048,5481,170991,255274,8644,39756,(-3644),789],#[0,4432,8865,101072,12288,8644,2500,(-259),789],#[0,(-6144),157731,663,508547,6144,2500,(-3644),(-9788)]],(-40),(-4788),2^60⟩ ⟨dn14,true,#[#[0,(-4432),1712,18096,45690,18096,1712,(-2721),24061],#[0,6144,8865,15009,10576,6144,1712,(-2721),(-7153)],#[0,162775,8865,180498,10576,6144,34102,(-2721),(-7153)],#[0,6144,8865,110925,188650,6144,1712,21450,(-7153)],#[0,6144,137441,383717,508253,391909,173489,(-2721),(-7153)]],(-40),(-3730),2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,8970,11554,15704,20876,34365,17162,8970,5174],#[0,14058,9650,36276,95667,52782,17162,8970,13448],#[0,11309,19501,20959,110960,47702,17162,8970,13448]],(-24),34324,2^60⟩ ⟨dn15,true,#[#[0,20294,28486,30907,18423,30907,28486,25902,19756],#[0,46376,6662,42370,84105,40215,19635,42272,18922],#[0,8192,10926,44745,34807,26615,19635,25902,18922]],(-26),45536,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,67534,49069,23604,30825,38045,46237,53458,61650],#[0,7220,15412,22633,68702,38045,63239,53458,60678],#[0,7220,27534,22633,38321,38045,63239,53458,60678]],(-24),91502,2^60⟩ ⟨dn16,true,#[#[0,276322,270503,251341,243723,256977,245760,286720,316932],#[0,40960,81920,122880,163840,194052,235012,275972,316932],#[0,40960,81920,122880,163840,194052,235012,275972,316932]],(-38),707592,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,47879,0,0,0,0,0,47879,573720],#[0,0,4740,4740,21960,0,0,0,26904],#[0,0,36864,0,9163,0,36864,0,138770],#[0,6856,39088,0,0,0,37844,0,0]],(-32),0,2^60⟩ ⟨dn17,true,#[#[0,47879,0,0,0,0,0,47879,590757],#[0,0,0,0,0,0,0,0,19756],#[0,0,0,0,9163,0,0,0,155806],#[0,0,36348,0,0,0,36348,3992,0]],(-32),0,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,16393,0,6144,38807,17517,12212,18356,24500],#[0,6144,25271,6983,12212,18356,38646,18356,24500]],(-16),24500,2^60⟩ ⟨dn18,true,#[#[0,4543,(-5339),(-14290),13109,(-16445),5983,439,(-2429)],#[0,10740,16884,10740,216041,8585,(-366),439,(-5705)]],(-14),439,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,18770,(-633),3659,(-633),3659,(-633),18770,487268],#[0,2564,0,4664,0,2564,0,1931,0],#[0,(-2564),11772,(-2564),14791,(-2564),11772,(-2564),78862],#[0,1931,2740,1931,144,6671,13433,1931,(-633)]],(-32),(-1266),2^60⟩ ⟨dn19,true,#[#[0,17675,(-1728),2564,(-1728),2564,(-1728),17675,503209],#[0,4292,0,4292,0,4292,0,2564,0],#[0,(-4292),10044,(-4292),13063,(-4292),10044,(-4292),94170],#[0,2564,0,2564,2368,2564,0,2564,(-1728)]],(-32),(-3456),2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-2),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,18810,50066,69480,66521,88141,55674,18810,992],#[0,18527,66625,66689,78977,250047,48871,12007,13448],#[0,23898,48162,66689,124032,83195,55674,18810,13448]],(-24),79969,2^60⟩ ⟨dn21,true,#[#[0,21283,58147,82781,68249,82781,58147,26891,13673],#[0,21283,57902,63165,316858,237519,49947,18691,20877],#[0,70952,45174,74738,114425,72583,58147,66848,20877]],(-24),89126,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,23064,48176,76848,87088,76848,53784,23064,32748],#[0,41153,102469,56864,67104,64024,104333,40409,0],#[0,29897,82308,257734,343313,76848,53784,23064,19984]],(-24),87088,2^60⟩ ⟨dn22,true,#[#[0,10044,40764,69436,72516,69436,40764,15652,35213],#[0,46687,99728,59284,69328,59284,110488,49048,2420],#[0,219546,52232,204722,72516,62276,58243,23932,5608]],(-24),74936,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,30453,0,(-3054),6180,(-3054),0,30453,541958],#[0,(-9234),0,(-3054),(-6180),(-3054),0,(-9234),215552],#[0,(-9234),28672,(-3054),(-6180),(-3054),28672,(-9234),115200]],(-24),(-12288),2^60⟩ ⟨dn23,true,#[#[0,30453,0,(-3054),6180,(-3054),0,30453,558995],#[0,(-9234),0,(-3054),(-6180),(-3054),0,(-9234),232588],#[0,(-9234),0,(-3054),8156,(-3054),0,(-9234),146572]],(-24),(-12288),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],(-16),2⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,15793,43401,22921,38228,22921,43401,15793,111555],#[0,15307,14160,34640,63064,39627,36273,38684,31185],#[0,28784,4988,47710,24321,39627,19147,32499,17192]],(-24),55420,2^60⟩ ⟨dn25,true,#[#[0,12670,40279,19799,35105,19799,40279,12670,125468],#[0,13352,7655,20480,33150,31054,33150,23925,8619],#[0,39275,10574,23399,82293,41529,10574,23925,10574]],(-24),43724,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,46432,97684,75580,99680,49152,12288,1852],#[0,15008,80048,61440,77452,66180,51004,15641,0],#[0,16860,165544,388914,75580,393984,51004,14140,1852]],(-24),75580,2^60⟩ ⟨dn26,true,#[#[0,12288,49152,64160,76448,99172,49152,15008,2720],#[0,12288,77308,61440,79676,61440,94590,15008,0],#[0,15008,51872,64160,417989,64160,49152,15008,2720]],(-24),76448,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,35029,84131,81748,83856,98254,79822,28565,(-7626)],#[0,2108,34433,222974,307484,224753,33271,(-22025),(-7626)],#[0,30990,78524,81748,83856,98254,79822,24526,(-7626)]],(-24),76229,2^60⟩ ⟨dn27,true,#[#[0,29669,78772,95049,85584,92894,74462,23205,5054],#[0,172241,37482,208189,85584,208189,67705,(-2256),5054],#[0,29669,82811,95049,85584,92894,78501,28813,5054]],(-24),90637,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-6101),(-17585),(-29873),(-62627),(-12249),(-13475),550,12838],#[0,14025,26313,63177,75465,162926,30423,18939,12838]],(-16),12838,2^60⟩ ⟨dn28,true,#[#[0,14151,(-21367),(-18085),16872,(-9220),3068,25377,37665],#[0,22308,34596,46884,43461,157301,59032,46744,37665]],(-16),37664,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,75473,0,(-28672),(-23499),(-28672),0,75473,658659],#[0,75473,104145,141009,127644,141009,104145,75473,371939]],(-16),104145,2^60⟩ ⟨dn29,true,#[#[0,75473,0,(-28672),(-23499),(-28672),0,75473,675695],#[0,75473,104145,141009,127644,141009,104145,75473,388975]],(-16),104145,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,(-2)⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,54993,0,(-30720),(-21451),(-30720),0,54993,609507],#[0,54993,85713,116433,107164,116433,85713,54993,322787]],(-16),85713,2^60⟩ ⟨dn31,true,#[#[0,54993,0,(-30720),(-21451),(-30720),0,54993,626543],#[0,54993,85713,116433,107164,116433,85713,54993,339823]],(-16),85713,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-9075),(-9552),(-38057),(-54441),(-40444),(-56828),(-69427),(-78502)],#[0,(-9075),(-21673),(-38057),(-24060),(-40444),(-56828),(-69427),(-78502)]],(-16),(-78502),2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-64972),(-107590),(-123974),(-173126),(-189510),(-232128),(-280716)],#[0,(-16384),(-64972),(-107590),(-123400),(-173126),(-189510),(-232128),(-280716)]],(-16),(-280716),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,18907,(-1573),(-59938),(-54704),(-41277),787,20284,40764],#[0,20480,61560,82040,95468,278232,106605,21857,40764]],(-16),40763,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-39976),(-86408),(-92748),(-86408),(-39976),(-18119),13673],#[0,21857,68288,88768,312938,231214,68288,22841,2361]],(-16),2360,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-37508),(-21124),(-20108),(-16384),(-32768),(-16384),0],#[0,16384,32768,16384,20108,21124,37508,22496,0]],(-16),0,2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-32768),(-16384),(-22332),(-16384),(-32768),(-16384),0],#[0,16384,32768,16384,22332,16384,32768,16384,0]],(-16),0,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-30303),(-81868),(-73611),(-74519),(-18482),(-23199),1377],#[0,24576,51320,75896,74988,83245,226564,25953,1377]],(-16),1377,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-33291),(-80264),(-72268),(-80264),(-16009),(-22215),2361],#[0,372141,58048,82624,74628,82624,58048,26937,2361]],(-16),2360,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,2⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,4292,(-17461),4292,0,36864,505362],#[0,36864,73728,88171,91189,88171,73728,36864,218642]],(-16),73728,2^60⟩ ⟨dn37,true,#[#[0,36864,0,4292,(-17461),4292,0,36864,522398],#[0,36864,75883,88171,91189,88171,75883,36864,235678]],(-16),73728,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18432),(-36864),(-18432),(-36231),(-8983),(-36231),(-17799),992],#[0,18432,36864,18432,36864,19065,37497,19065,633]],(-16),633,2^60⟩ ⟨dn38,true,#[#[0,(-18432),(-34503),(-16071),(-34503),(-16071),(-34503),(-16071),2361],#[0,18432,36864,18432,36864,18432,54146,20793,2361]],(-16),2361,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-85964),(-81803),(-78615),(-47775),(-23199),1377],#[0,24576,55416,79992,83180,87341,62765,25953,1377]],(-16),1377,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-84360),(-158088),(-84360),(-7817),(-22215),2361],#[0,24576,62144,405929,160448,135872,62144,26937,2361]],(-16),2360,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[(-1265482),(-1101642),(-1041172),(-878936),(-989972),(-507019),(-979732),(-504002),(-629115),(-350821),(-959252),902142,(-944720),(-332252),0,322489,(-989972),668981,(-947081),5918720,12877,(-213244),(-982786),1882819,(-433993),(-109136),124206,704045,(-1059604),9036800,(-1041172),564020,22723,(-379472),233192,9395200,(-944720),(-220948),159464,9241600,(-1265482),1853471,(-1265482),406676,963002,(-666192),(-1265482),9446400,(-979732),634587,(-531024),548096,(-1265482),1834606,(-356944),1573573,(-455960),(-539822),(-1265482),14712832,(-1265482),(-543918),960554,564020,(-330320),2089073,(-1265482),294144,(-522832),2561507,(-1265482),14123008,(-1265482),(-467430),1107184,507652,(-330320),2493845,(-1265482),13139968,124206],#[0,0,5037838,4195602,3938382,4195601,5055119,6692000,0,6694432,4491546,3219026,2568785,2374171,2568785,3219025,4493905,0,5040827,3219025,2198097,1732372,1597258,1732372,2198097,3219025,5070321,4195972,2568785,1732372,1431370,1348426,1431370,1732372,2568785,4195974,3936654,2374171,1597258,1348426,1265482,1348426,1597258,2374171,3956410,4200962,2568785,1732372,1431370,1348426,1431370,1732372,2568785,4214634,5052647,3219025,2198097,1732372,1597258,1732372,2198097,3224632,0,6681923,4492921,3219025,2568785,2374171,2568785,3219025,4495282,6689892,0,0,5071175,4196593,3939373,4196593,5077186,0,9207941],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def allowedList : Array (List Cell) := #[[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,51,57,58,59],[21,22,23,29,33,38,42,47,51,57,58,59],[13,20,24,37,43,56,60,67],[21,22,23,29,33,38,42,47,51,57,58,59],[12,13,14,28,34,37,43,46,52,66,68],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[11,12,13,14,15,20,24,28,34,37,43,44,46,52,56,60,65,66,67,68,69,76],[12,13,14,28,34,37,43,46,52,60,66,67,68],[11,12,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,68,69,76],[20,21,23,24,29,33,47,51,56,57,59,60],[10,16,26,35,44,53,55,61,64,70,74,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[4,11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[3,4,5,11,15,19,25,35,36,44,45,53,55,61,65,69,75,76,77],[11,15,19,25,35,44,53,55,61,65,69,75,76,77],[13,21,22,23,29,33,37,38,42,43,44,47,51,57,58,59,67,76],[2,6,10,16,18,27,35,36,44,45,53,54,64,70,74,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[62],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[11,12,14,15,19,25,28,34,36,44,46,52,55,61,65,66,68,69,76],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[10,16,26,35,44,53,54,64,70,71,74,75,76,77,78],[11,12,13,14,15,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76],[3,4,5,11,12,14,15,19,25,27,28,34,35,36,44,45,46,52,53,55,61,65,66,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,35,36,44,45,53,54,64,70,75,76,77,78],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[79],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,64,70,75,76,77],[10,11,15,16,19,25,27,35,36,44,45,53,55,61,64,65,69,70,75,76,77],[11,12,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,68,69,76],[2,3,4,5,6,10,16,18,27,35,36,44,45,53,54,64,70,75,76,77],[73],[12,13,14,20,21,23,24,28,29,33,34,37,43,44,46,47,51,52,56,57,59,60,66,67,68,76],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77],[2,3,4,5,6,10,15,16,18,27,35,36,44,45,53,54,64,69,70,75,76,77],[17],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,7,9,10,18,26,27,35,36,44,45,53,54,63,71,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,18,19,25,27,35,36,44,45,53,54,55,61,64,65,69,70,75,76,77],[2,6,10,16,18,26,35,36,44,45,53,54,64,70,74,75,76,77,78],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1],[20,21,22,23,24,29,33,38,42,47,51,56,57,58,59,60],[2,3,4,5,6,10,16,18,27,35,36,45,53,54,64,70,75,76,77],[12,13,14,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,10,16,18,27,35,36,45,53,54,64,70,75,76,77],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,7,9,10,18,27,35,36,44,45,53,54,63,64,71,74,75,76,77,78],[11,12,14,15,19,25,28,34,46,52,55,61,65,66,68,69],[2,6,7,9,10,18,27,35,36,44,45,53,54,63,64,71,74,75,76,77,78],[11,12,13,14,15,19,25,28,34,37,43,44,46,52,55,61,65,66,67,68,69,76],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,6,10,16,18,26,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,26,27,35,36,44,45,53,54,64,70,75,76,77],[4,11,12,13,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,67,68,69,76],[2,7,9,10,18,27,35,36,44,45,53,54,63,64,71,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,11,15,16,18,19,25,27,35,36,45,53,54,55,61,64,65,69,70,75,76,77],[12,13,14,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,66,67,68,76],[2,3,4,5,6,7,9,10,18,27,36,45,54,63,64,80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,6,10,16,18,26,35,36,44,45,53,54,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,18,27,35,36,45,53,54,64,70,75,76,77],[11,12,14,15,19,25,28,34,46,52,55,61,65,66,68,69],[2,3,4,5,6,7,9,10,18,27,35,36,44,45,53,54,63,64,71,75,76,77,80],[22,30,31,32,38,39,40,41,42,48,49,50,58],[72],[3,4,5,11,15,19,25,27,35,36,44,45,53,55,61,65,69,75,76,77]]
def places(i:Cell):List Cell := allowedList[i.val]?.getD []
def occupied(i:Cell):Finset Cell := (places i).toFinset
def x0(s:Cell):ℤ := ((s.val/9:ℕ):ℤ)-4
def y0(s:Cell):ℤ := ((s.val%9:ℕ):ℤ)-4
theorem coordinates(s:Cell):x s=2*x0 s ∧ y s=2*y0 s:=by constructor <;> simp only [x,y,x0,y0] <;> ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain0: ∀k:Fin 9,∀s:Cell,chart.allows (tile 0 k) s=true → chart.row (tile 0 k)+chart.col s-chart.salary (tile 0 k) s ≤ 18193 → s∈places (tile 0 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain1: ∀k:Fin 9,∀s:Cell,chart.allows (tile 1 k) s=true → chart.row (tile 1 k)+chart.col s-chart.salary (tile 1 k) s ≤ 18193 → s∈places (tile 1 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain2: ∀k:Fin 9,∀s:Cell,chart.allows (tile 2 k) s=true → chart.row (tile 2 k)+chart.col s-chart.salary (tile 2 k) s ≤ 18193 → s∈places (tile 2 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain3: ∀k:Fin 9,∀s:Cell,chart.allows (tile 3 k) s=true → chart.row (tile 3 k)+chart.col s-chart.salary (tile 3 k) s ≤ 18193 → s∈places (tile 3 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain4: ∀k:Fin 9,∀s:Cell,chart.allows (tile 4 k) s=true → chart.row (tile 4 k)+chart.col s-chart.salary (tile 4 k) s ≤ 18193 → s∈places (tile 4 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain5: ∀k:Fin 9,∀s:Cell,chart.allows (tile 5 k) s=true → chart.row (tile 5 k)+chart.col s-chart.salary (tile 5 k) s ≤ 18193 → s∈places (tile 5 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain6: ∀k:Fin 9,∀s:Cell,chart.allows (tile 6 k) s=true → chart.row (tile 6 k)+chart.col s-chart.salary (tile 6 k) s ≤ 18193 → s∈places (tile 6 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain7: ∀k:Fin 9,∀s:Cell,chart.allows (tile 7 k) s=true → chart.row (tile 7 k)+chart.col s-chart.salary (tile 7 k) s ≤ 18193 → s∈places (tile 7 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain8: ∀k:Fin 9,∀s:Cell,chart.allows (tile 8 k) s=true → chart.row (tile 8 k)+chart.col s-chart.salary (tile 8 k) s ≤ 18193 → s∈places (tile 8 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306055953 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 129 127 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 92 91 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 104160 0 57 54 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 41 41 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-987000) 0 36 35 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 904680 904680 28 27 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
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
theorem genuinePhysicalCeiling(q:Board)(h20:q 19=62)(h30:q 29=79)(h36:q 35=73)(h40:q 39=17)(h48:q 47=1)(h60:q 59=0)(h72:q 71=8)(h80:q 79=72): DelacorteNinePhysical.physical q≤298882:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({19,29,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h20
  · exact h30
  · exact h36
  · exact h40
  · exact h48
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298882 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
     have all:∀u v:Cell,chart.extra u v=true:=by decide +kernel
     exact all i (q i))
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem improvingBoardsUseOnlyThe1348GenuineEdges(q:Board)(pins:chart.frame.holds q)(high:298865≤DelacorteNinePhysical.physical q): ∀i,q i∈occupied i:=by
 have allSeats:∀i s:Cell,chart.extra i s=true:=by decide +kernel
 have allow:=fun i=>chart.permitted q pins (fun j=>allSeats j (q j)) i
 have physical:=DelacorteNinePhysical.scorePaysTheRealSalary q
 have sc:chart.scale=256:=rfl
 have row(j k:Fin 9):∀s:Cell,chart.allows (tile j k) s=true → chart.row (tile j k)+chart.col s-chart.salary (tile j k) s ≤ 18193 → s∈places (tile j k):=by
  fin_cases j
  · exact nativeDomain0 k
  · exact nativeDomain1 k
  · exact nativeDomain2 k
  · exact nativeDomain3 k
  · exact nativeDomain4 k
  · exact nativeDomain5 k
  · exact nativeDomain6 k
  · exact nativeDomain7 k
  · exact nativeDomain8 k
 intro i
 have t:=singleChairToll chart q freeChairs (by decide) pins (fun j=>allSeats j (q j)) chairs menus allBills i
 rw [sc,total] at t
 have bound:chart.row i+chart.col (q i)-chart.salary i (q i) ≤ 18193:=by omega
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
 have hz:=row j k
 rw [e] at hz
 exact List.mem_toFinset.mpr (hz (q i) (allow i) bound)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [9,49,69]
def pinnedDonors : List Cell := [19,29,39,59,79]
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2909),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5608),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,5617,(-8686),(-2462),5617,0,0,0,0,0,0,0,0,0,(-10573),0,(-3516),0,0,0,0,0,0,0,0,(-402),0,0,0,0,0,0,0,(-406),(-38601),0,0,0,0,0,0,0,0,5651,0,0,0,0,0,0,0,(-20884),(-6637),0,0,0,0,0,0,0,0,0,(-22001),0,0,0,0,0,(-8190),0,0,0,0,(-8190),3870,(-24558),0,0,0],#[0,0,0,(-16367),(-16367),(-16367),(-16368),(-16366),0,(-16368),(-16367),0,0,0,0,0,0,0,(-19482),0,0,0,0,0,0,0,0,(-16368),0,0,0,0,0,0,0,0,(-16368),0,0,0,0,0,0,0,0,(-16367),0,0,0,0,0,0,0,0,(-16368),0,0,0,0,0,0,0,0,(-16366),(-30250),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-16366)]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,20501,4117,0,4117,20500,0,0,0,20501,0,0,0,0,0,20501,0,0,4117,0,0,0,0,0,4117,0,(-30504),(-23478),0,0,0,0,0,(-23478),(-50260),0,4117,0,0,0,0,0,4117,0,0,20501,0,0,0,0,0,14893,0,0,0,20501,4117,0,4117,20501,0,0,0,0,0,0,(-33224),0,0,0,0],#[0,0,8192,17926,(-10135),20421,22022,0,0,0,8192,0,0,0,0,0,5832,0,8192,0,0,0,0,0,0,0,0,25695,0,0,0,0,0,0,0,34310,(-8408),0,0,0,0,0,0,0,0,31748,0,0,0,0,0,0,0,13832,15364,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,30216,0,0,0,0,34312,32614,28518,0,0,0],#[0,0,(-10574),(-22845),(-18749),(-14653),(-8176),(-4057),0,(-12272),(-18749),0,0,0,0,0,0,0,(-19482),0,0,0,0,0,0,0,0,(-412999),0,0,0,0,0,0,0,0,(-16368),0,0,0,0,0,0,0,0,(-405157),0,0,0,0,0,0,0,0,(-8176),0,0,0,0,0,0,0,0,4114,(-16248),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30232]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [14,44,74]
def pinnedDonors : List Cell := [29,59]
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,(-42899),(-42899),0,0,0,0,0,(-38718),0,0,0,(-38719),0,0,0,(-44326),0,0,0,0,0,(-38718),0,0,0,0,0,0,0,0,0,(-38719),(-38719),0,0,0,0,0,0,0,(-38719),(-44801),0,0,0,0,0,0,0,(-38718),0,(-38718),0,0,0,0,0,(-38718),0,0,0,(-38718),0,0,0,(-38718),0,0,0,0,0,(-38717),(-38718),(-38717),0,0,0],#[0,0,0,0,0,0,(-2),0,0,0,0,0,0,0,0,0,(-2),0,(-3115),0,0,0,0,0,0,0,(-1958),0,0,0,0,0,0,0,0,(-4),(-7786),0,0,0,0,0,0,0,(-4),(-13869),0,0,0,0,0,0,0,(-4),(-2),0,0,0,0,0,0,0,0,0,(-2),0,0,0,0,0,(-5),0,0,0,(-11274),(-3),(-4),(-4),(-4),0,0],#[0,0,0,0,0,0,(-15188),0,0,0,(-69272),0,0,0,0,0,(-20225),0,(-9315),0,0,0,0,0,0,0,(-8158),0,0,0,0,0,0,0,0,(-19489),(-5772),0,0,0,0,0,0,0,(-6606),21852,0,0,0,0,0,0,0,7254,(-11272),0,0,0,0,0,0,0,0,0,(-1884),0,0,0,0,0,(-23941),0,0,0,(-11274),14353,(-71197),(-36011),(-9346),0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,(-30907),(-61322),(-73806),0,0,0,0,0,(-76174),0,0,0,(-76175),0,0,0,(-76174),0,0,0,0,0,(-76174),0,0,0,0,0,0,0,0,0,(-74179),(-59595),0,0,0,0,0,0,0,(-79351),(-79166),0,0,0,0,0,0,0,(-92839),0,(-76174),0,0,0,0,0,(-81782),0,0,0,(-76174),0,0,0,(-76174),0,0,0,0,0,(-74798),(-62315),(-74798),0,0,0],#[0,0,(-6662),0,0,0,(-19637),0,0,0,(-60434),0,0,0,0,0,(-56332),0,(-12765),0,0,0,0,0,0,0,(-30530),0,0,0,0,0,0,0,0,(-55202),(-103453),0,0,0,0,0,0,0,(-114593),(-66651),0,0,0,0,0,0,0,(-71708),(-17164),0,0,0,0,0,0,0,0,0,(-55348),0,0,0,0,0,(-51247),0,0,0,(-31384),(-55821),(-97557),(-53667),(-33087),0,0],#[0,0,(-10926),0,0,0,(-34823),0,0,0,(-88773),0,0,0,0,0,(-57436),0,(-28816),0,0,0,0,0,0,0,(-46581),0,0,0,0,0,0,0,0,(-59370),(-116732),0,0,0,0,0,0,0,(-136488),(-25850),0,0,0,0,0,0,0,(-59370),(-28434),0,0,0,0,0,0,0,0,0,(-19046),0,0,0,0,0,(-58813),0,0,0,(-35648),(-43840),(-119452),(-76074),(-42429),0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [22,45,68]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-59161),(-48075),(-54254),(-48075),(-59161),0,0,0,0,(-48075),0,0,0,(-48075),0,0,0,(-48075),(-54254),0,0,0,(-54254),(-48075),(-48075),0,0,(-48075),0,0,0,(-48075),0,0,0,0,(-59161),(-48075),(-54254),(-48075),(-59161),0,0,0,0,0,0,(-48075),0,0,0,0,0,0,0,0,(-48076),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,(-1),(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,(-1),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,(-1042),0,0,0,0,0,(-1042),0,0,0,0,0,0,0,0,0,0,0,(-14337),0,0,0,0,0,(-14337),(-1),0,0,0,0,0,0,0,0,0,0,(-1042),0,0,0,0,0,(-6650),0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,(-1),0,0,0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-36633),0,0,0,0,0,0,(-59161),(-45021),(-60434),(-45021),(-59161),0,0,0,0,(-45021),0,0,0,(-45021),0,0,0,(-84708),(-60434),0,0,0,(-60434),(-84708),(-613250),0,0,(-45021),0,0,0,(-45021),0,0,0,0,(-59161),(-45021),(-60434),(-45021),(-59161),0,0,0,0,0,0,(-84708),0,0,0,0,0,0,0,0,(-596214),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,12288,15413,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,12288,0,0,15413,0,0,0,0,0,15413,(-226409),0,12288,0,0,0,0,0,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,15413,12288,0,0,0,0,0,0,0,(-209373),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,12288,1077,12288,0,0,0,0,(-20480),(-28672),0,0,0,(-28672),(-20480),0,0,12288,0,0,0,0,0,12288,0,0,1077,0,0,0,0,0,1077,(-140393),0,12288,0,0,0,0,0,12288,0,0,(-20480),(-28672),0,0,0,(-28672),(-26088),0,0,0,0,12288,1077,12288,0,0,0,0,0,0,0,(-123357),0,0,0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [24,49,74]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,(-25576),(-25577),(-25576),(-25577),0,0,0,(-25577),(-26640),0,0,0,(-26640),(-25577),0,0,(-25577),0,0,0,0,0,(-25577),0,0,(-25577),0,0,0,0,0,(-25577),(-25577),0,(-25577),0,0,0,0,0,(-25577),0,0,(-25577),(-26640),0,0,0,(-26640),(-31185),0,0,0,(-25576),(-25576),(-25577),(-25576),(-25576),0,0,0,0,0,0,(-25577),0,0,0,0],#[0,0,0,(-11301),3002,(-3222),(-11302),0,0,0,(-5684),0,0,0,0,0,4889,0,(-5282),0,0,0,0,0,0,0,0,(-5282),0,0,0,0,0,0,0,(-5279),32916,0,0,0,0,0,0,0,0,(-11336),0,0,0,0,0,0,0,1526,952,0,0,0,0,0,0,0,0,0,16317,0,0,0,0,0,2505,0,0,0,0,2506,(-9555),18874,0,0,0],#[0,0,0,0,0,0,(-5794),0,0,0,56864,0,0,0,0,0,7817,0,(-6207),0,0,0,0,0,0,0,(-4249),0,0,0,0,0,0,0,0,7081,(-16376),0,0,0,0,0,0,0,(-5802),(-50083),0,0,0,0,0,0,0,(-19662),(-1137),0,0,0,0,0,0,0,0,0,(-10524),0,0,0,0,0,11532,0,0,0,(-3832),(-26761),58788,23603,(-3062),0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,(-56072),(-61168),(-76475),(-61168),(-81649),0,0,0,(-81648),(-110320),0,0,0,(-110320),(-81648),0,0,(-61168),0,0,0,0,0,(-61168),0,0,(-76475),0,0,0,0,0,(-76475),(-189273),0,(-61168),0,0,0,0,0,(-61168),0,0,(-81648),(-110320),0,0,0,(-110320),(-87256),0,0,0,(-81648),(-61168),(-76475),(-61168),(-81648),0,0,0,0,0,0,(-172237),0,0,0,0],#[0,0,(-7655),(-31781),(-30148),(-34276),(-44452),0,0,0,(-34343),0,0,0,0,0,(-34343),0,(-19442),0,0,0,0,0,0,0,0,(-39922),0,0,0,0,0,0,0,(-48538),(-30148),0,0,0,0,0,0,0,0,(-50963),0,0,0,0,0,0,0,(-46720),(-35321),0,0,0,0,0,0,0,0,0,(-35719),0,0,0,0,0,(-60104),0,0,0,0,(-49159),(-73890),(-43365),0,0,0],#[0,0,(-10574),0,0,0,(-16368),0,0,0,(-11195),0,0,0,0,0,(-44892),0,(-11195),0,0,0,0,0,0,0,(-19811),0,0,0,0,0,0,0,0,(-51203),(-40697),0,0,0,0,0,0,0,(-40697),(-89710),0,0,0,0,0,0,0,(-69863),(-20284),0,0,0,0,0,0,0,0,0,(-82298),0,0,0,0,0,(-44892),0,0,0,(-31598),(-67352),(-40697),(-35118),(-30828),0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def globalFees(d:ℕ)(i s:Cell):ℤ := match d with
 | 10 => D10.extra i s
 | 15 => D15.extra i s
 | 23 => D23.extra i s
 | 25 => D25.extra i s
 | _ => 0
def globalDividend(d:ℕ):ℤ := match d with
 | 10 => 24558
 | 15 => 49993
 | 23 => 59161
 | 25 => 37064
 | _ => 0
def rowValues : Array ℤ := #[0,163840,224309,386545,275509,758462,285749,761479,636365,914660,306229,2167624,320761,933229,1304199,1587970,275509,1934464,318400,5918720,1278358,1052237,330770,3148301,857065,1156345,1389689,1969527,205877,9036800,224309,1829501,1288205,886009,1498674,9395200,320761,1044534,1424946,9241600,0,3118953,0,1672158,2228485,599289,0,9446400,285749,1905752,734457,1813577,0,3100089,908537,2839055,809521,725659,0,14712832,0,721563,2226037,1829501,935161,3354556,0,1559625,742649,3843355,0,14123008,0,798052,2385073,1773133,935161,3759328,0,13139968,1389689]
def seatValues : Array ℤ := #[0,0,3772355,2930119,2672899,2930119,3789638,5426518,0,5428949,3226063,1953543,1303303,1108690,1303303,1953544,3228423,0,3778458,1953543,932615,466891,331776,466891,932615,1953543,3804839,2930491,1303303,466891,165888,82944,165888,466891,1303303,2930492,2671172,1108690,331776,82944,0,82944,331776,1108690,2690928,2935479,1303303,466891,165888,82944,165888,466891,1303303,2949152,3787165,1953543,932615,466891,331776,466891,932615,1959151,0,5416440,3227439,1953543,1303303,1108690,1303303,1953543,3229800,5424409,0,0,3805693,2931111,2673892,2931111,3811704,0,7942458]
def ro(i:Cell):ℤ:=rowValues[i.val]?.getD 0
def co(s:Cell):ℤ:=seatValues[s.val]?.getD 0
theorem jointPhysicalTotal : (∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,chart.low d)-(∑d∈Icc 1 40,globalDividend d)=306035091:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
theorem sumOfListedOwners (L:List Cell)(good:L.Nodup)(f:Cell→ℤ):
 (∑i∈L.toFinset,f i)=(L.map f).sum:=by
 induction L with
 | nil=>simp
 | cons i xs ih=>
  have h:=List.nodup_cons.mp good
  simp [List.toFinset_cons,h.1,ih h.2]
theorem trueFixedAndFreeAxis(q:Board)(f:ReifiedOriginal.Frame)(held:f.holds q)
 (d:ℕ)(v:Cell→ℤ)(half:Cell→ℤ)(coord:∀s,v s=2*half s)
 (P L:List Cell)(physical:labels d=(P++L).toFinset)(distinct:(P++L).Nodup)
 (pinned:∀i∈P,i∈f.pinned)(off:ℤ)(numeric:(P.map (fun i=>half (f.pos i))).sum=off):
 (∑i∈labels d,v (q i))=2*(off+(L.map (fun i=>half (q i))).sum):=by
 have fix:(P.map (fun i=>half (q i)))=(P.map (fun i=>half (f.pos i))):=by
  apply List.map_congr_left
  intro i hi
  rw [held i (pinned i hi)]
 calc
  _ = (∑i∈labels d,2*half (q i)):=by apply Finset.sum_congr rfl; intro i _; exact coord _
  _ = 2*(∑i∈labels d,half (q i)):=by rw [Finset.mul_sum]
  _ = _:=by rw [physical,sumOfListedOwners (P++L) distinct, List.map_append,List.sum_append,fix,numeric]
theorem trueSparseWageList(q:Board)(L:List Cell)(nd:L.Nodup)(g w fee:Cell→Cell→ℤ)
 (inside:∀i∈L,g i (q i)-w i (q i)=fee i (q i))
 (outside:∀i∉L,g i (q i)-w i (q i)=0):
 (∑i,g i (q i))-(∑i,w i (q i))=(L.map (fun i=>fee i (q i))).sum:=by
 have trim:(∑i∈L.toFinset,(g i (q i)-w i (q i)))=∑i,(g i (q i)-w i (q i)):=by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  exact outside i (by simpa using h)
 rw [←Finset.sum_sub_distrib,←trim,←sumOfListedOwners L nd]
 apply Finset.sum_congr rfl
 intro i hi
 exact inside i (by simpa using hi)
theorem trueOriginalBankFromJointTwoAxis(d:ℕ)(sc lo bonus m ox oy:ℤ)(q:Board)
 (w:Wage)(g fee:Cell→Cell→ℤ)(L:List Cell)(a b:Cell→ℤ)
 (s1:(∑i∈labels d,x (q i))=2*(ox+(L.map (fun i=>a (q i))).sum))
 (s2:(∑i∈labels d,y (q i))=2*(oy+(L.map (fun i=>b (q i))).sum))
 (incomes:(∑i,g i (q i))-(∑i,w d i (q i))=(L.map (fun i=>fee i (q i))).sum)
 (scale:m=4*sc*(d.totient:ℤ))
 (safe:lo+bonus+(L.map (fun i=>fee i (q i))).sum ≤ m*((ox+(L.map (fun i=>a (q i))).sum)^2+(oy+(L.map (fun i=>b (q i))).sum)^2)):
 lo+bonus+(∑i,g i (q i)) ≤ bank sc w q d:=by
 unfold bank scatter
 rw [s1,s2]
 rw [←incomes,scale] at safe
 linarith only [safe]
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def actualChairTest (a b c:Cell): Bool := decide ((-38445)+[fees 9 a,fees 49 b,fees 69 c].sum ≤ 4096*((3+[x0 a,x0 b,x0 c].sum)^2+(3+[y0 a,y0 b,y0 c].sum)^2))
def restOfActualChairs (a:Cell) : Bool := (places 49).all (fun b=>(places 69).all (fun c=>actualChairTest a b c))
theorem allRealFirstChairs : (places 9).all restOfActualChairs=true := by
 have good11 : restOfActualChairs 11=true := by decide +kernel
 have good12 : restOfActualChairs 12=true := by decide +kernel
 have good14 : restOfActualChairs 14=true := by decide +kernel
 have good15 : restOfActualChairs 15=true := by decide +kernel
 have good19 : restOfActualChairs 19=true := by decide +kernel
 have good25 : restOfActualChairs 25=true := by decide +kernel
 have good28 : restOfActualChairs 28=true := by decide +kernel
 have good34 : restOfActualChairs 34=true := by decide +kernel
 have good36 : restOfActualChairs 36=true := by decide +kernel
 have good37 : restOfActualChairs 37=true := by decide +kernel
 have good43 : restOfActualChairs 43=true := by decide +kernel
 have good44 : restOfActualChairs 44=true := by decide +kernel
 have good46 : restOfActualChairs 46=true := by decide +kernel
 have good52 : restOfActualChairs 52=true := by decide +kernel
 have good55 : restOfActualChairs 55=true := by decide +kernel
 have good61 : restOfActualChairs 61=true := by decide +kernel
 have good65 : restOfActualChairs 65=true := by decide +kernel
 have good66 : restOfActualChairs 66=true := by decide +kernel
 have good68 : restOfActualChairs 68=true := by decide +kernel
 have good69 : restOfActualChairs 69=true := by decide +kernel
 have good76 : restOfActualChairs 76=true := by decide +kernel
 change ([11,12,14,15,19,25,28,34,36,37,43,44,46,52,55,61,65,66,68,69,76]:List Cell).all restOfActualChairs=true
 simp only [List.all_cons,List.all_nil,good11,good12,good14,good15,good19,good25,good28,good34,good36,good37,good43,good44,good46,good52,good55,good61,good65,good66,good68,good69,good76,Bool.true_and]
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): (-38445)+(donors.map (fun i=>fees i (q i))).sum ≤ 4096*((3+(donors.map (fun i=>x0 (q i))).sum)^2+(3+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have posa : q 9∈places 9 := List.mem_toFinset.mp (held 9 (by decide))
 have posb : q 49∈places 49 := List.mem_toFinset.mp (held 49 (by decide))
 have posc : q 69∈places 69 := List.mem_toFinset.mp (held 69 (by decide))
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allRealFirstChairs _ posa) _ posb) _ posc)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 10+24558+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 10:=by
 have shape:labels 10=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 10 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 3 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 10 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 3 (by decide +kernel)
 have fastCharge:∀i:Cell,(places i).all (fun s=>decide (extra i s-chart.pay 10 i s=(if i∈donors then fees i s else 0)))=true:=by decide +kernel
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 10 i s=(if i∈donors then fees i s else 0):=by
  intro i s hs
  exact of_decide_eq_true (List.all_eq_true.mp (fastCharge i) s hs)
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 10 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 10 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 10) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 10 chart.scale (chart.low 10) 24558 4096 3 3 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 10+24558=(-38445):=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D10
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def actualChairTest (a b c:Cell): Bool := decide (129853+[fees 14 a,fees 44 b,fees 74 c].sum ≤ 8192*((0+[x0 a,x0 b,x0 c].sum)^2+((-1)+[y0 a,y0 b,y0 c].sum)^2))
def restOfActualChairs (a:Cell) : Bool := (places 44).all (fun b=>(places 74).all (fun c=>actualChairTest a b c))
theorem allRealFirstChairs : (places 14).all restOfActualChairs=true := by
 have good3 : restOfActualChairs 3=true := by decide +kernel
 have good4 : restOfActualChairs 4=true := by decide +kernel
 have good5 : restOfActualChairs 5=true := by decide +kernel
 have good11 : restOfActualChairs 11=true := by decide +kernel
 have good15 : restOfActualChairs 15=true := by decide +kernel
 have good19 : restOfActualChairs 19=true := by decide +kernel
 have good25 : restOfActualChairs 25=true := by decide +kernel
 have good35 : restOfActualChairs 35=true := by decide +kernel
 have good36 : restOfActualChairs 36=true := by decide +kernel
 have good44 : restOfActualChairs 44=true := by decide +kernel
 have good45 : restOfActualChairs 45=true := by decide +kernel
 have good53 : restOfActualChairs 53=true := by decide +kernel
 have good55 : restOfActualChairs 55=true := by decide +kernel
 have good61 : restOfActualChairs 61=true := by decide +kernel
 have good65 : restOfActualChairs 65=true := by decide +kernel
 have good69 : restOfActualChairs 69=true := by decide +kernel
 have good75 : restOfActualChairs 75=true := by decide +kernel
 have good76 : restOfActualChairs 76=true := by decide +kernel
 have good77 : restOfActualChairs 77=true := by decide +kernel
 change ([3,4,5,11,15,19,25,35,36,44,45,53,55,61,65,69,75,76,77]:List Cell).all restOfActualChairs=true
 simp only [List.all_cons,List.all_nil,good3,good4,good5,good11,good15,good19,good25,good35,good36,good44,good45,good53,good55,good61,good65,good69,good75,good76,good77,Bool.true_and]
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 129853+(donors.map (fun i=>fees i (q i))).sum ≤ 8192*((0+(donors.map (fun i=>x0 (q i))).sum)^2+((-1)+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have posa : q 14∈places 14 := List.mem_toFinset.mp (held 14 (by decide))
 have posb : q 44∈places 44 := List.mem_toFinset.mp (held 44 (by decide))
 have posc : q 74∈places 74 := List.mem_toFinset.mp (held 74 (by decide))
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allRealFirstChairs _ posa) _ posb) _ posc)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 15+49993+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 15:=by
 have shape:labels 15=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 15 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 15 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins (-1) (by decide +kernel)
 have fastCharge:∀i:Cell,(places i).all (fun s=>decide (extra i s-chart.pay 15 i s=(if i∈donors then fees i s else 0)))=true:=by decide +kernel
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 15 i s=(if i∈donors then fees i s else 0):=by
  intro i s hs
  exact of_decide_eq_true (List.all_eq_true.mp (fastCharge i) s hs)
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 15 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 15 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 15) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 15 chart.scale (chart.low 15) 49993 8192 0 (-1) q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 15+49993=129853:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D15
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def actualChairTest (a b c:Cell): Bool := decide (34585+[fees 22 a,fees 45 b,fees 68 c].sum ≤ 22528*((0+[x0 a,x0 b,x0 c].sum)^2+(0+[y0 a,y0 b,y0 c].sum)^2))
def restOfActualChairs (a:Cell) : Bool := (places 45).all (fun b=>(places 68).all (fun c=>actualChairTest a b c))
theorem allRealFirstChairs : (places 22).all restOfActualChairs=true := by
 have good13 : restOfActualChairs 13=true := by decide +kernel
 have good20 : restOfActualChairs 20=true := by decide +kernel
 have good21 : restOfActualChairs 21=true := by decide +kernel
 have good22 : restOfActualChairs 22=true := by decide +kernel
 have good23 : restOfActualChairs 23=true := by decide +kernel
 have good24 : restOfActualChairs 24=true := by decide +kernel
 have good29 : restOfActualChairs 29=true := by decide +kernel
 have good33 : restOfActualChairs 33=true := by decide +kernel
 have good37 : restOfActualChairs 37=true := by decide +kernel
 have good38 : restOfActualChairs 38=true := by decide +kernel
 have good42 : restOfActualChairs 42=true := by decide +kernel
 have good43 : restOfActualChairs 43=true := by decide +kernel
 have good44 : restOfActualChairs 44=true := by decide +kernel
 have good47 : restOfActualChairs 47=true := by decide +kernel
 have good51 : restOfActualChairs 51=true := by decide +kernel
 have good56 : restOfActualChairs 56=true := by decide +kernel
 have good57 : restOfActualChairs 57=true := by decide +kernel
 have good58 : restOfActualChairs 58=true := by decide +kernel
 have good59 : restOfActualChairs 59=true := by decide +kernel
 have good60 : restOfActualChairs 60=true := by decide +kernel
 have good67 : restOfActualChairs 67=true := by decide +kernel
 have good76 : restOfActualChairs 76=true := by decide +kernel
 change ([13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76]:List Cell).all restOfActualChairs=true
 simp only [List.all_cons,List.all_nil,good13,good20,good21,good22,good23,good24,good29,good33,good37,good38,good42,good43,good44,good47,good51,good56,good57,good58,good59,good60,good67,good76,Bool.true_and]
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 34585+(donors.map (fun i=>fees i (q i))).sum ≤ 22528*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have posa : q 22∈places 22 := List.mem_toFinset.mp (held 22 (by decide))
 have posb : q 45∈places 45 := List.mem_toFinset.mp (held 45 (by decide))
 have posc : q 68∈places 68 := List.mem_toFinset.mp (held 68 (by decide))
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allRealFirstChairs _ posa) _ posb) _ posc)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 23+59161+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 23:=by
 have shape:labels 23=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 23 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 23 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have fastCharge:∀i:Cell,(places i).all (fun s=>decide (extra i s-chart.pay 23 i s=(if i∈donors then fees i s else 0)))=true:=by decide +kernel
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 23 i s=(if i∈donors then fees i s else 0):=by
  intro i s hs
  exact of_decide_eq_true (List.all_eq_true.mp (fastCharge i) s hs)
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 23 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 23 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 23) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 23 chart.scale (chart.low 23) 59161 22528 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 23+59161=34585:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D23
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def actualChairTest (a b c:Cell): Bool := decide (136208+[fees 24 a,fees 49 b,fees 74 c].sum ≤ 20480*((0+[x0 a,x0 b,x0 c].sum)^2+(0+[y0 a,y0 b,y0 c].sum)^2))
def restOfActualChairs (a:Cell) : Bool := (places 49).all (fun b=>(places 74).all (fun c=>actualChairTest a b c))
theorem allRealFirstChairs : (places 24).all restOfActualChairs=true := by
 have good11 : restOfActualChairs 11=true := by decide +kernel
 have good12 : restOfActualChairs 12=true := by decide +kernel
 have good13 : restOfActualChairs 13=true := by decide +kernel
 have good14 : restOfActualChairs 14=true := by decide +kernel
 have good15 : restOfActualChairs 15=true := by decide +kernel
 have good19 : restOfActualChairs 19=true := by decide +kernel
 have good20 : restOfActualChairs 20=true := by decide +kernel
 have good24 : restOfActualChairs 24=true := by decide +kernel
 have good25 : restOfActualChairs 25=true := by decide +kernel
 have good28 : restOfActualChairs 28=true := by decide +kernel
 have good34 : restOfActualChairs 34=true := by decide +kernel
 have good37 : restOfActualChairs 37=true := by decide +kernel
 have good43 : restOfActualChairs 43=true := by decide +kernel
 have good44 : restOfActualChairs 44=true := by decide +kernel
 have good46 : restOfActualChairs 46=true := by decide +kernel
 have good52 : restOfActualChairs 52=true := by decide +kernel
 have good55 : restOfActualChairs 55=true := by decide +kernel
 have good56 : restOfActualChairs 56=true := by decide +kernel
 have good60 : restOfActualChairs 60=true := by decide +kernel
 have good61 : restOfActualChairs 61=true := by decide +kernel
 have good65 : restOfActualChairs 65=true := by decide +kernel
 have good66 : restOfActualChairs 66=true := by decide +kernel
 have good67 : restOfActualChairs 67=true := by decide +kernel
 have good68 : restOfActualChairs 68=true := by decide +kernel
 have good69 : restOfActualChairs 69=true := by decide +kernel
 have good76 : restOfActualChairs 76=true := by decide +kernel
 change ([11,12,13,14,15,19,20,24,25,28,34,37,43,44,46,52,55,56,60,61,65,66,67,68,69,76]:List Cell).all restOfActualChairs=true
 simp only [List.all_cons,List.all_nil,good11,good12,good13,good14,good15,good19,good20,good24,good25,good28,good34,good37,good43,good44,good46,good52,good55,good56,good60,good61,good65,good66,good67,good68,good69,good76,Bool.true_and]
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 136208+(donors.map (fun i=>fees i (q i))).sum ≤ 20480*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have posa : q 24∈places 24 := List.mem_toFinset.mp (held 24 (by decide))
 have posb : q 49∈places 49 := List.mem_toFinset.mp (held 49 (by decide))
 have posc : q 74∈places 74 := List.mem_toFinset.mp (held 74 (by decide))
 exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allRealFirstChairs _ posa) _ posb) _ posc)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 25+37064+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 25:=by
 have shape:labels 25=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 25 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 25 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have fastCharge:∀i:Cell,(places i).all (fun s=>decide (extra i s-chart.pay 25 i s=(if i∈donors then fees i s else 0)))=true:=by decide +kernel
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 25 i s=(if i∈donors then fees i s else 0):=by
  intro i s hs
  exact of_decide_eq_true (List.all_eq_true.mp (fastCharge i) s hs)
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 25 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 25 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 25) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 25 chart.scale (chart.low 25) 37064 20480 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 25+37064=136208:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.D25
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner0: ∀k:Fin 9,(places (tile 0 k)).all (fun s=>decide (chart.salary (tile 0 k) s ≤ ro (tile 0 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 0 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner1: ∀k:Fin 9,(places (tile 1 k)).all (fun s=>decide (chart.salary (tile 1 k) s ≤ ro (tile 1 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 1 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner2: ∀k:Fin 9,(places (tile 2 k)).all (fun s=>decide (chart.salary (tile 2 k) s ≤ ro (tile 2 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 2 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner3: ∀k:Fin 9,(places (tile 3 k)).all (fun s=>decide (chart.salary (tile 3 k) s ≤ ro (tile 3 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 3 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner4: ∀k:Fin 9,(places (tile 4 k)).all (fun s=>decide (chart.salary (tile 4 k) s ≤ ro (tile 4 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 4 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner5: ∀k:Fin 9,(places (tile 5 k)).all (fun s=>decide (chart.salary (tile 5 k) s ≤ ro (tile 5 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 5 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner6: ∀k:Fin 9,(places (tile 6 k)).all (fun s=>decide (chart.salary (tile 6 k) s ≤ ro (tile 6 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 6 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner7: ∀k:Fin 9,(places (tile 7 k)).all (fun s=>decide (chart.salary (tile 7 k) s ≤ ro (tile 7 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 7 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner8: ∀k:Fin 9,(places (tile 8 k)).all (fun s=>decide (chart.salary (tile 8 k) s ≤ ro (tile 8 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 8 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem uncappedOriginal73factorialPhysicalScore(q:Board)(held:chart.frame.holds q):DelacorteNinePhysical.physical q≤298864:=by
 by_contra! contra
 have hi:298865≤DelacorteNinePhysical.physical q:=by omega
 have within:=improvingBoardsUseOnlyThe1348GenuineEdges q held hi
 have bills(d:ℕ)(hd:d∈Icc 1 40): chart.low d+globalDividend d+(∑i,globalFees d i (q i))≤bank chart.scale chart.pay q d:=by
  have real:=genuineBillForOneDivisor chart q freeChairs (by decide) held chairs allBills d hd
  obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hd
  interval_cases d
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · exact D10.trueBankFromThisDonor q held within
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · exact D15.trueBankFromThisDonor q held within
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · exact D23.trueBankFromThisDonor q held within
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · exact D25.trueBankFromThisDonor q held within
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
  · simpa only [globalDividend,globalFees,Finset.sum_const_zero,add_zero] using real
 have byRow(j k:Fin 9):(places (tile j k)).all (fun s=>decide (chart.salary (tile j k) s ≤ ro (tile j k)+co s+(∑d∈Icc 1 40,globalFees d (tile j k) s)))=true:=by
  fin_cases j
  · exact jointOriginalOwner0 k
  · exact jointOriginalOwner1 k
  · exact jointOriginalOwner2 k
  · exact jointOriginalOwner3 k
  · exact jointOriginalOwner4 k
  · exact jointOriginalOwner5 k
  · exact jointOriginalOwner6 k
  · exact jointOriginalOwner7 k
  · exact jointOriginalOwner8 k
 have wages(i:Cell): (0:ℤ)+prize chart.scale chart.pay i (q i) ≤ ro i+co (q i)+(∑d∈Icc 1 40,globalFees d i (q i)):=by
  rw [zero_add,chart.trueSalary i (q i) menus]
  let j:Fin 9:=⟨i.val/9,by omega⟩
  let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
  have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
  have h:=byRow j k
  rw [e] at h
  exact of_decide_eq_true (List.all_eq_true.mp h (q i) (List.mem_toFinset.mp (within i)))
 have joint:=wholeOriginalSpatialInvoice q chart.scale chart.pay globalFees ro co chart.low (fun _=>0) globalDividend wages bills
 have sc:chart.scale=256:=rfl
 simp only [Finset.sum_const_zero,add_zero,sc] at joint
 have total:=jointPhysicalTotal
 have correct:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired
end

section
namespace RealPrintedTwentyAndThirtyRemainingFarGrid
open Finset ElevenPhysicalPinsNearBoard.DelacorteNinePhysical ElevenPhysicalPinsNearBoard.RealNineGridDual ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal
theorem actualRoom4 : H4 :=by
 intro q a b c _flat x y z ht h30
 let w:=q.trans finProdFinEquiv
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have real:physical w=OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1):=unflatten q
 have pay : TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.chart.frame.holds w := by
   intro i hi
   change i ∈ ({19,29,35,39,47,59,71,79}:Finset (Fin 81)) at hi
   simp only [Finset.mem_insert,Finset.mem_singleton] at hi
   rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact ht
   · exact h30
   · exact x
   · exact y
   · exact z
   · exact ra
   · exact rb
   · exact rc
 rw [← real]
 exact TrueLowDonorRankSixOriginalEightPinsWithThirtyAt79.Paired.uncappedOriginal73factorialPhysicalScore w pay
end RealPrintedTwentyAndThirtyRemainingFarGrid
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := RealPrintedTwentyAndThirtyRemainingFarGrid.actualRoom4
