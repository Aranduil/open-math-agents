import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1
/- Two genuine original 9 by 9 grid upper bounds: one three-owner bill excludes 20 off seat 62 at score 298864; once 20 is fixed, all boards with 24 off seats 18 and 54 score at most 298827. Credit: @damred with OpenAI. -/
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
def frame : Frame := ⟨{19,29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,79,0,0,0,0,0,72,0,0,0,71,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0]⟩
def freeChairs : ℕ := 597374748396991692143870
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[19,29,35,39,47,59,71,79],#[32,0,32,1,32,2,32,3,32,4,32,5,32,6,32,7,32,8,32,32,32,9,32,10,32,11,32,12,32,32,32,13,32,14,32,32,32,15,32,32,32,16,32,17,32,18,32,32,32,19,32,20,32,21,32,22,32,23,32,32,32,24,32,25,32,26,32,27,32,28,32,32,32,29,32,30,32,31,32,32,32]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752],#[(-752),(-564),(-376),(-188),0,188,376,564,752]],(-244),(-1128),2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-242),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[29,35,47,59,71],#[22,22,0,22,22,1,22,22,2,22,22,3,22,22,4,22,22,5,22,22,6,22,22,7,22,22,8,22,22,22,22,22,9,22,22,22,22,22,10,22,22,11,22,22,12,22,22,22,22,22,13,22,22,14,22,22,15,22,22,22,22,22,16,22,22,17,22,22,18,22,22,22,22,22,19,22,22,20,22,22,21]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)]],(-168),116,2^60⟩ ⟨dn3,true,#[#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)]],(-170),129,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,23,27,31,43,51,55,63,67,75],#[19,35,39,47,59,71,79],#[13,13,13,0,13,13,13,1,13,13,13,2,13,13,13,3,13,13,13,13,13,13,13,4,13,13,13,5,13,13,13,6,13,13,13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,8,13,13,13,9,13,13,13,13,13,13,13,10,13,13,13,11,13,13,13,13,13,13,13,12,13,13,13,13,13]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880]],(-100),(-3940),2^60⟩ ⟨dn4,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-96),(-2680),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632]],(-84),(-4316),2^60⟩ ⟨dn5,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-82),(-2010),2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880],#[(-7880),(-5910),(-3940),(-1970),0,1970,3940,5910,7880]],(-56),(-7880),2^60⟩ ⟨dn6,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-58),(-2010),2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)],#[116,87,58,29,0,(-29),(-58),(-87),(-116)]],(-48),0,2^60⟩ ⟨dn8,true,#[#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)],#[172,129,86,43,0,(-43),(-86),(-129),(-172)]],(-32),344,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432],#[(-13432),(-10074),(-6716),(-3358),0,3358,6716,10074,13432]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304],#[(-7304),(-5478),(-3652),(-1826),0,1826,3652,5478,7304]],(-56),0,2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-3678),(-3132),12217,42609,11783,4749,8143,66194],#[0,546,(-3132),(-7228),14365,(-4817),(-3443),653,4047],#[0,3394,7490,360696,9410,11275,138157,9553,4047]],(-20),915,2^60⟩ ⟨dn10,true,#[#[0,(-1209),(-1964),6189,1378,6189,715,2808,24346],#[0,(-1209),1141,386,29945,(-533),3563,2808,2054],#[0,(-754),3342,345672,2422,1667,129475,3263,2054]],(-18),844,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,4096,26623,(-10257),13182,(-8477),102456,20162,24258],#[0,100992,499839,80410,159488,82248,500822,20162,24258]],(-16),24258,2^60⟩ ⟨dn12,true,#[#[0,243181,262821,227987,247176,228074,279415,258048,262144],#[0,61440,194374,462920,670568,725238,735430,848394,507232]],(-16),262144,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632],#[(-8632),(-6474),(-4316),(-2158),0,2158,4316,6474,8632]],(-48),0,2^60⟩ ⟨dn13,true,#[#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680],#[(-2680),(-2010),(-1340),(-670),0,670,1340,2010,2680]],(-48),0,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,4864,9728,25077,17605,24643,17609,16685,42365],#[0,3822,8687,33030,96551,21427,20503,21431,20507],#[0,3822,8687,13551,17605,127764,20503,21431,20507],#[0,51989,8918,13782,17605,21427,20503,21431,20739],#[0,3822,8687,13551,19695,362597,20503,21431,20507]],(-40),58618,2^60⟩ ⟨dn14,true,#[#[0,3564,7127,15280,42839,15280,9806,7581,66983],#[0,3564,7127,12030,14255,12030,9719,7581,11145],#[0,(-2311),1252,135151,8379,112710,9806,7581,5270],#[0,54094,7127,10691,213027,12117,9892,55132,11145],#[0,(-2311),1252,4816,10960,11943,9806,7581,5270]],(-40),24793,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,24916,19624,26659,24328,32379,28372,38037,29297],#[0,29776,4704,52453,103176,51458,24439,37518,21429],#[0,13245,11756,43508,24328,42930,21318,17557,21429]],(-24),45757,2^60⟩ ⟨dn15,true,#[#[0,20263,13497,23116,16350,24542,16350,24542,18894],#[0,16612,4381,46575,93280,44350,16350,24542,16350],#[0,8192,9425,24542,94706,24542,16350,24542,16350]],(-26),40892,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,11656,16777,18164,18997,23884,25525,24777,29297],#[0,4520,9040,13560,18997,17333,26047,23860,29297],#[0,4987,27597,13560,21752,17333,25525,26455,29297]],(-22),42857,2^60⟩ ⟨dn16,true,#[#[0,38280,41927,30093,25375,31519,44779,42558,34366],#[0,8192,14336,17183,25375,17183,38907,42558,34366],#[0,8192,11039,17183,25375,17183,34366,42558,34366]],(-24),59741,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,55353,9885,9258,14201,13574,18516,65337,609459],#[0,4942,8238,9258,14201,13574,18516,17890,62287],#[0,4942,41440,9258,19806,13574,50187,17890,174969],#[0,4942,46273,9258,25642,15252,18516,19537,22832]],(-32),45664,2^60⟩ ⟨dn17,true,#[#[0,50338,6908,4793,8247,6132,9586,57882,596185],#[0,3454,6768,4793,8247,6132,9586,7472,10926],#[0,3454,6734,4793,14634,6132,9586,7472,162533],#[0,3454,6908,4793,8247,6132,9586,7645,10926]],(-32),21850,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,1180,(-15425),(-3282),33105,(-4278),4310,10454,16598],#[0,6144,14732,168198,14732,147132,32023,32147,16598]],(-16),16598,2^60⟩ ⟨dn18,true,#[#[0,(-3592),(-15309),(-11731),20637,(-13957),(-3340),2804,8948],#[0,6144,16761,158614,227846,156388,24257,18113,8948]],(-16),8948,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,22618,2720,9291,7036,13607,11352,32602,519380],#[0,3524,7198,7839,11514,12155,15830,14875,23129],#[0,1928,14962,6244,24984,10560,32341,14875,127560],#[0,(-955),4316,6244,17716,10560,29485,14875,15667]],(-32),32470,2^60⟩ ⟨dn19,true,#[#[0,16168,(-1691),3391,(-352),4730,987,23712,504671],#[0,(-713),1339,626,2678,3304,4017,274,5357],#[0,(-3743),6329,(-2404),2678,(-1065),11859,274,97992],#[0,(-3743),1339,(-2404),2678,(-1065),4017,274,2326]],(-32),(-1143),2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-4),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,47861,49152,93259,89996,98979,57899,60982,29297],#[0,28556,40844,211789,300618,98979,53562,53190,20990],#[0,45721,40844,82449,131125,81454,60580,53462,20990]],(-24),110985,2^60⟩ ⟨dn21,true,#[#[0,50260,50077,90832,82018,92258,52929,54538,20009],#[0,25110,37398,69730,285322,92258,45438,42461,16350],#[0,32711,40960,77011,121667,74785,52929,40641,16350]],(-24),98367,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,20480,48116,70066,47683,28360,22061,40484],#[0,36307,84387,47683,65075,49029,108805,51072,20125],#[0,20245,30485,40725,50965,59539,49299,34412,13167]],(-24),71090,2^60⟩ ⟨dn22,true,#[#[0,10240,19179,39620,49860,39620,21858,14257,19662],#[0,24170,84387,39620,54669,39620,100807,38776,12571],#[0,11887,22127,31067,41307,39620,32020,21780,4017]],(-24),53877,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,34822,4316,3277,14989,7593,12947,44807,574593],#[0,(-6182),5067,3711,2274,7593,12947,5551,248429],#[0,(-7396),30428,3277,15873,7593,39175,5551,148294]],(-24),13144,2^60⟩ ⟨dn23,true,#[#[0,29808,1339,(-1188),9036,151,4017,37351,561319],#[0,(-8884),1339,(-1188),(-3679),151,4017,(-4607),235907],#[0,(-8625),3783,(-928),10960,411,6635,(-4607),136119]],(-24),(-4457),2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],0,16⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,37786,63686,42850,61142,42792,71449,37699,149583],#[0,15387,25569,44083,58237,46959,58179,41866,23517],#[0,18292,2876,40662,120067,46959,26479,41866,26421]],(-24),84658,2^60⟩ ⟨dn25,true,#[#[0,11366,35778,20100,35372,20100,35778,14892,122446],#[0,15271,18696,32827,35372,35086,35372,29877,15873],#[0,27343,2259,49594,34104,51021,14606,29877,14606]],(-24),49977,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,12288,49152,84909,71503,90196,57032,24109,27563],#[0,10063,71343,59215,84799,60562,95761,24829,13167],#[0,10063,112341,59215,71503,331763,131155,24109,13167]],(-24),84670,2^60⟩ ⟨dn26,true,#[#[0,7581,43145,81268,64218,82607,45823,11599,17927],#[0,53754,71343,58111,81352,58111,87763,68360,12571],#[0,1706,37270,49558,57139,317905,119029,11599,5491]],(-24),69709,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,26568,45544,46939,48621,50260,49492,32491,19700],#[0,1681,13026,30189,275338,50260,18828,18061,19700],#[0,25137,45544,46939,48621,50260,49492,31060,19700]],(-24),68320,2^60⟩ ⟨dn27,true,#[#[0,32168,49713,44642,40816,43756,47941,29509,10760],#[0,(-3826),(-837),22384,40816,22384,3635,7820,10760],#[0,32168,51144,44642,40816,43756,49371,29509,10760]],(-24),51576,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-1130),(-26717),(-39005),(-62920),(-26056),(-13768),(-2440),9848],#[0,12288,23616,153717,230490,147476,36566,57785,9848]],(-16),9848,2^60⟩ ⟨dn28,true,#[#[0,(-6889),(-24810),(-23270),10035,(-23270),(-10982),2167,14455],#[0,13148,25436,151240,25436,149901,39265,26977,14455]],(-16),14454,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,78914,226,(-25618),(-18526),(-21302),8858,88898,690364],#[0,80040,110201,144507,136097,148389,118081,88898,403457]],(-16),117570,2^60⟩ ⟨dn29,true,#[#[0,78914,4865,(-22468),(-19465),(-21129),7543,86457,682105],#[0,78914,107586,144537,134594,145789,110264,86457,395385]],(-16),115129,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,(-2)⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,58434,226,(-27666),(-16478),(-23350),8858,68418,641212],#[0,59560,91769,122922,115617,126804,99649,68418,354305]],(-16),99138,2^60⟩ ⟨dn31,true,#[#[0,55442,1873,(-27507),(-20409),(-26168),4552,62986,629961],#[0,58434,89154,119961,114114,121213,91832,62986,346233]],(-16),93705,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,9966,(-1939),(-4112),22318,(-2165),14219,18512,0],#[0,(-16384),(-14219),2165,25839,4112,21018,(-9966),0]],(-16),0,2^60⟩ ⟨dn32,true,#[#[0,(-16384),(-10183),(-11897),7961,(-10471),(-15482),(-31866),(-16091)],#[0,15775,(-609),(-5620),14238,(-4194),(-4664),293,(-16091)]],(-16),(-16091),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-21884),(-66478),(-63283),(-60758),(-13136),8817,29297],#[0,21954,69575,259970,350806,242561,75295,49777,29297]],(-16),29297,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-26461),(-70639),(-71261),(-69213),(-23609),(-3129),18275],#[0,20480,66084,247951,334724,239485,72785,37831,17351]],(-16),17351,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-32768),(-16282),6604,(-16715),(-26535),(-10151),6233],#[0,16384,32768,22949,22019,22617,81810,22617,6233]],(-16),6233,2^60⟩ ⟨dn34,true,#[#[0,(-13400),(-32591),(-16207),(-24375),(-16207),(-30053),(-9382),14093],#[0,20671,69156,23209,31377,23209,80928,23209,7002]],(-16),7002,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-21147),(-64496),(-48650),(-63150),3272,(-8277),16299],#[0,24576,175036,79449,545930,80795,56219,40875,16299]],(-16),16299,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-21147),(-68231),(-55230),(-68231),(-4727),(-11503),13073],#[0,24576,174994,81303,535859,418181,56727,37649,13073]],(-16),13072,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,0⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,226,6797,(-9597),11113,8858,46849,533627],#[0,37991,75606,85336,93310,89218,83486,46849,246719]],(-16),83712,2^60⟩ ⟨dn37,true,#[#[0,36864,4865,9948,(-10536),11287,7543,44407,525367],#[0,36864,73728,85366,91807,86618,76406,44407,238647]],(-16),81271,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-10151),(-23048),(-4616),(-19538),671,(-15167),3265,21697],#[0,18432,36864,24966,41235,26312,44744,31848,21697]],(-16),21696,2^60⟩ ⟨dn38,true,#[#[0,(-9879),(-23941),(-5509),(-23941),(-5509),(-21263),(-2831),17927],#[0,18432,36864,21110,39938,21110,53284,31505,15601]],(-16),15601,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-11481),(-64430),(-50995),(-58710),21685,4844,29420],#[0,24576,63553,364993,470164,93849,69273,53996,29420]],(-16),29419,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-14428),(-68714),(-59096),(-67288),4844,(-7225),18275],#[0,24576,126654,354325,460140,86065,61489,41927,17351]],(-16),17351,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],0,0⟩
def chart : Sheet := ⟨frame,256,#[1305858,1469698,1536354,1693376,1582467,2062247,1592707,2062247,1944035,2241026,1613187,3238333,1627840,2258659,2578682,2620476,1602130,3239061,1634524,5918720,2611582,2329335,1600820,4054825,2161050,2461844,2663886,3284555,1524251,9036800,1539691,3152725,2589375,2217215,2830532,12025856,1638586,2384994,2765503,9241600,1305858,4416961,1305858,2977025,3545910,1918053,1305858,12091392,1592707,3249374,2058646,3127821,1305858,4391522,2212794,4154205,2130354,2047514,1305858,14712832,1305858,2043418,3541090,3159001,2239418,4631330,1305858,2896753,2061066,5131475,1305858,14123008,1305858,2110133,3692735,3104652,2239418,5034845,1305858,10265600,2663886],#[0,4109600,2432699,1595803,1344928,1598483,2454481,4144624,0,0,1877238,633661,(-11020),(-202210),(-9767),639019,1899885,4154164,2438652,636637,(-380119),(-845052),(-974082),(-843713),(-377439),644678,2474626,1604473,(-8015),(-843564),(-1139970),(-1222914),(-1139970),(-840885),(-4255),1627764,1358918,(-201271),(-974082),(-1222914),(-1305858),(-1222914),(-974081),(-193726),1383942,1614452,(-3757),(-839248),(-1139970),(-1222914),(-1139970),(-836569),3,1637741,2480334,653901,(-371487),(-836420),(-973706),(-835081),(-368807),661941,0,4190136,1919432,659556,1754,(-192224),3095,664915,1940546,0,0,4186485,2497582,1642134,1391259,1644814,2519363,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851621214859839668223,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=305999150 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 157920 0 122 121 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-24360) (-36120) 84 85 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1654800 562800 50 48 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 1812720 562800 42 41 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 1654800 562800 28 29 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 1812720 562800 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ (-24360) (-36120) 24 16 (by decide +kernel)
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 2820720 1533840 28 28 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 1812720 562800 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
open Finset PublicNineGrid
private theorem pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := acceptsTheOriginalBank _ _ _ _ _ 1812720 562800 24 24 (by decide +kernel)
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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
theorem genuinePhysicalCeiling(q:Board)(h20:q 19=62)(h30:q 29=79)(h36:q 35=72)(h40:q 39=71)(h48:q 47=80)(h60:q 59=0)(h72:q 71=8)(h80:q 79=9)(admissible:q 23 ∉ ({18,54}:Finset Cell)): DelacorteNinePhysical.physical q≤298827:=by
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
 have cap:=PublicNineGrid.originalBound chart freeChairs 298827 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=23 → v ∉ ({18,54}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
def frame : Frame := ⟨{29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,0,0,0,0,0,72,0,0,0,71,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0]⟩
def freeChairs : ℕ := 597379360083010119531774
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[29,35,39,47,59,71,79],#[33,0,33,1,33,2,33,3,33,4,33,5,33,6,33,7,33,8,33,9,33,10,33,11,33,12,33,13,33,33,33,14,33,15,33,33,33,16,33,33,33,17,33,18,33,19,33,33,33,20,33,21,33,22,33,23,33,24,33,33,33,25,33,26,33,27,33,28,33,29,33,33,33,30,33,31,33,32,33,33,33]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-256),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-258),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[29,35,47,59,71],#[22,22,0,22,22,1,22,22,2,22,22,3,22,22,4,22,22,5,22,22,6,22,22,7,22,22,8,22,22,22,22,22,9,22,22,22,22,22,10,22,22,11,22,22,12,22,22,22,22,22,13,22,22,14,22,22,15,22,22,22,22,22,16,22,22,17,22,22,18,22,22,22,22,22,19,22,22,20,22,22,21]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-168),0,2^60⟩ ⟨dn3,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-170),0,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,43,51,55,63,67,75],#[35,39,47,59,71,79],#[14,14,14,0,14,14,14,1,14,14,14,2,14,14,14,3,14,14,14,4,14,14,14,5,14,14,14,6,14,14,14,7,14,14,14,14,14,14,14,14,14,14,14,8,14,14,14,14,14,14,14,9,14,14,14,10,14,14,14,14,14,14,14,11,14,14,14,12,14,14,14,14,14,14,14,13,14,14,14,14,14]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-112),0,2^60⟩ ⟨dn4,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-112),0,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,34,44,49,54,64,69,74],#[29,39,59,79],#[12,12,12,12,0,12,12,12,12,1,12,12,12,12,2,12,12,12,12,3,12,12,12,12,4,12,12,12,12,12,12,12,12,12,5,12,12,12,12,12,12,12,12,12,6,12,12,12,12,7,12,12,12,12,8,12,12,12,12,12,12,12,12,12,9,12,12,12,12,10,12,12,12,12,11,12,12,12,12,12,12]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-96),0,2^60⟩ ⟨dn5,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-98),2048,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[0,1993,22222,6035,16637,10131,30414,14281,154912],#[0,3362,3987,5980,30664,9967,25539,14008,16001],#[0,2048,4041,6035,8028,10021,12015,14008,16001],#[0,37051,3987,6035,8028,10021,12015,15498,16001],#[0,1993,4041,6035,8028,10021,12015,14008,16001],#[0,1993,4041,6035,8028,10021,12015,14008,16001],#[0,1993,4041,6035,8028,10021,12015,14008,16001],#[0,1993,4041,6035,8028,10076,12015,14008,16001]],(-56),55975,2^60⟩ ⟨dn6,true,#[#[0,2048,26821,6089,16691,10185,35013,14336,174209],#[0,2075,157443,73271,56194,10213,12261,14281,16302],#[0,2048,4096,6144,8192,10213,12233,14309,16329],#[0,2048,4096,352970,8192,10240,12261,699661,16329],#[0,2048,4096,6144,8192,10240,12261,14281,16329],#[0,2048,4096,6144,8192,10240,12261,14281,16329],#[0,2048,4096,6144,8192,10240,12261,14281,16329],#[0,2048,4096,6144,12261,14309,12261,14281,16329]],(-58),59145,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,0,22343,0,8554,0,22343,0,145733],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-48),0,2^60⟩ ⟨dn8,true,#[#[0,(-1945),16672,(-1945),(-541),(-1945),16672,(-1945),155880],#[0,1404,17528,5354,(-2461),1404,(-541),(-1057),(-2461)],#[0,47717,1920,1404,0,544838,0,1404,789633],#[0,3865,1920,1404,0,1404,0,1404,(-2461)],#[0,1404,(-2461),1404,(-541),(-1057),(-2461),(-1057),(-2461)],#[0,3865,1920,1404,0,1404,0,1404,(-2461)]],(-32),(-5463),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[0,1101,3511,4612,7022,8708,11703,11634,238280],#[0,2763,3511,7745,52122,9432,10533,12943,14044],#[0,13816,18218,5921,7022,9432,10533,12943,14044],#[0,2410,3511,47772,7022,9432,10533,12943,14044],#[0,2410,3511,5921,238143,9432,10533,12943,14044],#[0,2410,3511,5921,7022,9432,10533,12943,14044],#[0,2410,18218,5921,7022,9432,11750,12943,14044]],(-56),49154,2^60⟩ ⟨dn9,true,#[#[0,1193,18678,4704,4773,8800,26870,9385,255274],#[0,1193,2387,3580,4773,5967,7160,8353,9547],#[0,1193,10022,3580,4773,5967,7160,8353,9547],#[0,1193,2387,40938,81050,28494,7160,41156,9547],#[0,1193,2387,3580,4773,143805,7160,8353,9547],#[0,1193,2387,6279,4773,10375,7160,8353,9547],#[0,1193,2387,3580,4773,5967,7160,8353,9547]],(-56),33411,2^60⟩
def dn10 : Donors := ⟨#[9,19,49,69],#[29,39,59,79],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-1420),(-1009),11733,36671,11733,7788,11775,65702],#[0,387507,239837,205778,181420,89043,242520,11775,10355],#[0,(-1420),2567,2800,3389,7377,11364,14308,10355],#[0,3987,7974,387040,8975,12784,13195,11775,10355]],(-32),20709,2^60⟩ ⟨dn10,true,#[#[0,7236,8083,21261,16166,21261,17316,21303,64440],#[0,401786,266182,208634,177221,77562,17316,21303,25399],#[0,3987,8083,12070,16058,13235,17207,21303,25290],#[0,(-2823),9356,13452,9356,13344,17316,14493,18480]],(-34),47866,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,27792,5003,6900,8797,10996,13195,35984,535015],#[0,2199,4398,6597,8797,10996,13195,15394,33610],#[0,2199,24543,20867,8797,10996,13195,15394,17593],#[0,3753,4398,6597,8797,10996,13195,15394,17593],#[0,2199,4398,10996,33886,10996,13195,15394,53625],#[0,2199,4398,6597,8797,10996,13195,15394,17593],#[0,2199,4398,17140,42078,17140,13195,15394,39289]],(-56),61575,2^60⟩ ⟨dn11,true,#[#[0,28665,5875,7772,9669,11868,14067,36857,555130],#[0,2199,4398,7470,9669,11868,14067,16266,41536],#[0,2199,4834,13897,9669,24378,14067,16266,18902],#[0,36020,4398,7034,9669,11868,14067,16266,18466],#[0,2199,4834,11868,34758,11868,14067,16266,73739],#[0,2199,4834,7470,269641,141854,14067,16266,18902],#[0,2199,4834,18012,42950,18012,14067,16266,59403]],(-56),65063,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,12288,29909,12288,14446,26734,30830,31414,35510],#[0,4096,4680,141979,224172,142569,19126,31414,35510]],(-16),35510,2^60⟩ ⟨dn12,true,#[#[0,245233,114688,159744,196608,226898,281340,258048,262144],#[0,61440,244113,159744,714130,225280,783627,258048,262144]],(-16),262144,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,22018,5003,11398,10006,15494,13195,30210,514904],#[0,2501,5003,7504,8192,12507,13195,15696,18198],#[0,1292,47293,64417,127930,44224,13799,14487,16989],#[0,2318,21318,5691,8192,10693,13195,15696,16384],#[0,2501,5003,17744,42682,17744,13799,15696,39591],#[0,2501,43748,7504,10006,12507,14404,15696,18198]],(-48),51569,2^60⟩ ⟨dn13,true,#[#[0,23762,5875,12271,11751,16367,14067,31954,535891],#[0,2938,5875,32855,11751,14688,15108,17005,26970],#[0,420,37745,6295,9233,12170,15108,14487,17425],#[0,52300,5875,8813,11751,11130,14067,17005,19943],#[0,2938,5875,19053,43991,19053,15108,17005,60142],#[0,420,93768,21521,9233,280438,15108,14487,17425]],(-48),54791,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,8526,11852,24594,49532,24594,20649,21721,45615],#[0,3061,8987,14913,113816,23901,24973,26045,24782],#[0,3061,17684,14913,20839,23901,24973,23710,24782],#[0,55804,8987,14913,20839,23901,24973,50984,24782],#[0,5926,11852,17778,20839,23901,152764,26045,27647]],(-40),70403,2^60⟩ ⟨dn14,true,#[#[0,6144,9907,23084,48022,23084,19139,20211,63348],#[0,3635,9779,30055,24575,25647,21703,25847,23847],#[0,1072,7216,10978,16995,159503,21703,28577,23847],#[0,6017,9779,15923,19559,20631,21703,56311,26228],#[0,3635,9779,13542,19686,20631,21703,22775,23847]],(-40),64687,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,18134,26046,24889,25107,29466,34843,31329,23882],#[0,7489,13207,24119,120383,67036,28659,26728,31087],#[0,10913,19105,27297,121737,60921,27535,38780,31087]],(-24),56193,2^60⟩ ⟨dn15,true,#[#[0,8348,16697,24889,18570,28985,25930,22416,36587],#[0,34958,1873,10221,18570,26762,18570,20017,11825],#[0,10531,1873,10221,101633,26762,18570,20017,11825]],(-26),38586,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,8192,16286,21511,23776,26087,25083,21387,20463],#[0,8192,13319,21511,63732,16891,25083,18197,20463],#[0,8192,13319,21511,40160,16891,25083,18197,20463]],(-22),41973,2^60⟩ ⟨dn16,true,#[#[0,21518,13925,16157,23119,24203,41226,38046,39048],#[0,8192,13843,14927,33025,24121,31084,38046,39048],#[0,8192,13843,14927,60695,24121,31084,38046,39048]],(-24),62167,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,49337,4096,4171,8192,8267,12288,57529,599568],#[0,75,6246,4651,8192,8267,12288,12363,52460],#[0,75,10063,4171,12725,8267,18255,12363,171862],#[0,4021,42403,8117,10383,12213,28597,22847,16384]],(-32),28822,2^60⟩ ⟨dn17,true,#[#[0,53183,7942,8016,12038,12112,16134,61375,622656],#[0,4021,4096,8117,12139,12213,16235,16309,20331],#[0,4021,34993,8117,12139,12213,43185,16309,190519],#[0,4021,39980,8117,12139,12213,47654,20155,20331]],(-32),40559,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,5406,943,7087,3942,10086,16613,25325,31469],#[0,8712,15240,21384,27528,24383,30527,26064,31469]],(-16),31469,2^60⟩ ⟨dn18,true,#[#[0,(-6144),(-12288),(-9589),23341,(-7853),4464,11744,10038],#[0,(-570),11747,17891,13483,19627,22326,16182,10038]],(-16),10038,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,22890,4096,10492,8192,14588,12288,31082,515777],#[0,3324,8385,7420,12481,11516,16577,15612,23430],#[0,3324,9283,7420,24166,11516,26271,15612,113234],#[0,(-965),4096,7420,24841,11516,17773,15612,16384]],(-32),35320,2^60⟩ ⟨dn19,true,#[#[0,22890,4096,10492,8192,14588,12288,31082,535019],#[0,(-2300),4096,1796,8192,5892,12288,9988,34191],#[0,(-2300),4096,1796,18542,5892,21521,9988,126854],#[0,(-2300),4096,2740,8192,5892,16334,9988,16384]],(-32),24072,2^60⟩
def bank20 : Tariff := .one ⟨#[39,59,79],(-8),(-8)⟩ 19
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,28680,47568,81271,79441,87695,56364,41875,20463],#[0,36864,49152,243198,331753,248657,56364,41875,31087],#[0,55466,40912,86971,139336,88037,56364,74705,31087]],(-24),110527,2^60⟩ ⟨dn21,true,#[#[0,36864,56187,83118,78170,87214,65420,50931,38435],#[0,9694,50436,214406,295761,65882,49255,31432,11265],#[0,10030,29018,65882,113799,65882,45715,27891,11265]],(-24),89434,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,30435,55313,65251,55011,38627,22528,26625],#[0,5060,65609,35494,56041,49528,79286,23190,6806],#[0,24576,44771,239991,344448,55011,39288,23190,26322]],(-24),72056,2^60⟩ ⟨dn22,true,#[#[0,9502,30132,54574,58415,54272,37888,21790,31978],#[0,18043,82222,48914,61970,48175,94023,62817,31978],#[0,(-2385),18246,28486,37987,66674,37987,21837,11550]],(-24),69965,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,32999,4096,3975,16143,8071,12288,41191,568894],#[0,(-8071),4096,3975,241,8071,12288,4217,245199],#[0,(-8071),24271,3975,14577,8071,40960,4217,159183]],(-24),12287,2^60⟩ ⟨dn23,true,#[#[0,32999,4096,3975,16143,8071,12288,41191,588136],#[0,(-8071),4096,3975,241,8071,12288,4217,264442],#[0,(-8071),4096,3975,241,8071,12288,4217,164090]],(-24),12287,2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],0,16⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,10309,30940,18139,30789,18139,39737,10309,120220],#[0,12650,17112,34524,73064,34524,30789,26694,14044],#[0,24790,0,63571,30789,34524,14044,26694,14044]],(-24),44833,2^60⟩ ⟨dn25,true,#[#[0,(-118),20949,10457,23107,10457,30182,2627,131780],#[0,12650,10761,25253,53342,28185,23107,20355,7705],#[0,12650,2932,59915,23107,47471,7705,28185,7705]],(-24),30812,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,5748,42612,81506,72845,85176,51408,18036,18650],#[0,1642,38506,50794,79231,63696,69103,18036,8887],#[0,17945,54809,67097,72845,63696,51408,18036,25190]],(-24),81732,2^60⟩ ⟨dn26,true,#[#[0,7004,43868,56156,66168,82515,52060,19292,26001],#[0,12288,70034,60128,81074,61907,83312,72604,29973],#[0,(-4930),31934,61907,451670,61907,49619,19292,15031]],(-24),81199,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,24500,45830,64262,69523,69424,70504,50855,26739],#[0,5261,26591,211361,69523,223392,26975,26838,26739],#[0,35905,45830,64262,69523,69424,69287,50855,26739]],(-24),96262,2^60⟩ ⟨dn27,true,#[#[0,30831,48171,66603,64717,72408,68458,50026,43425],#[0,(-1886),33539,195982,288615,58116,39684,35734,43425],#[0,30831,55807,66603,64717,72408,68458,50026,43425]],(-24),108142,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-2824),(-20397),(-11824),(-69549),(-20331),(-22100),(-8323),3965],#[0,13777,26065,157438,233650,148932,24362,12074,3965]],(-16),3965,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-35410),(-47698),(-8094),(-43290),(-34055),(-21767),(-20621)],#[0,1146,13434,134293,207686,132047,14789,2501,(-20621)]],(-16),(-20621),2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,76248,0,(-24576),(-18794),(-20480),8192,84440,683823],#[0,76248,104920,141784,131906,145880,113112,84440,397103]],(-16),113112,2^60⟩ ⟨dn29,true,#[#[0,76248,0,(-24576),(-18794),(-20480),8192,84440,703065],#[0,76248,104920,141784,131906,145880,113112,84440,416345]],(-16),113112,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,(-2)⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,55768,0,(-26624),(-16746),(-22528),8192,63960,634671],#[0,55768,86488,117208,111426,121304,94680,63960,347951]],(-16),94680,2^60⟩ ⟨dn31,true,#[#[0,55768,0,(-26624),(-16746),(-22528),8192,63960,653913],#[0,55768,86488,117208,111426,121304,94680,63960,367193]],(-16),94680,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-16384),0,757,(-6431),9953,10710,3382,3936],#[0,553,(-6774),(-6017),10367,3179,3936,20320,3936]],(-16),3935,2^60⟩ ⟨dn32,true,#[#[0,13042,312,5936,17222,838,6462,10670,0],#[0,(-10670),(-6462),(-838),(-17222),(-5936),(-312),(-13042),0]],(-16),0,2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-40960),(-78692),(-58212),(-60148),(-12623),7857,28337],#[0,20480,68005,88485,86549,287609,87383,48817,28337]],(-16),28337,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-25910),(-76870),(-71286),(-79158),(-17718),2762,34070],#[0,20480,87108,268589,94527,100112,79632,43722,23242]],(-16),23241,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-35699),(-19315),(-35219),(-18835),(-24753),(-8369),8015],#[0,16384,32768,26850,43234,27330,61861,27330,8015]],(-16),8015,2^60⟩ ⟨dn34,true,#[#[0,(-14195),(-26977),(-10593),(-18167),(-10593),(-21691),(-127),80385],#[0,21564,37948,26850,34424,26850,43234,30451,16257]],(-16),16256,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-16598),(-60175),(-41526),(-59695),(-2316),(-7092),17484],#[0,24576,184934,77179,575280,459649,53083,42060,17484]],(-16),17484,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-21311),(-69644),(-58049),(-69644),(-8033),(-11843),12733],#[0,24576,196499,442389,556384,435409,189894,37309,12733]],(-16),12733,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,0⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,0,6396,(-13974),10492,8192,45056,529751],#[0,36864,73728,89388,95894,93484,81920,45056,243031]],(-16),81920,2^60⟩ ⟨dn37,true,#[#[0,36864,0,6396,(-13974),10492,8192,45056,548993],#[0,36864,77100,89388,95894,93484,85292,45056,262273]],(-16),81920,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-18209),(-32243),(-15842),(-28877),(-11265),(-23447),(-5015),13417],#[0,18432,36864,28778,42294,29259,45661,31627,13417]],(-16),13417,2^60⟩ ⟨dn38,true,#[#[0,(-13719),(-28650),(-10218),(-27707),(-6122),(-19418),349,18781],#[0,19766,38198,28055,46487,28999,47431,32499,18781]],(-16),18780,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-122880),(-167743),(-94015),15007,4289,28865],#[0,24576,98304,389311,502167,406196,153742,53441,28865]],(-16),28865,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-69829),(-61171),(-67512),3147,(-1334),23242],#[0,24576,66178,351961,84413,93071,148651,47818,23242]],(-16),23242,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],0,0⟩
def chart : Sheet := ⟨frame,256,#[(-832402),(-668562),(-599292),(-443392),(-554236),(-58477),(-543996),(-76697),(-183635),122124,(-504597),1131001,(-489858),133893,443155,474593,(-535979),1145692,(-492544),1284600,466568,225918,(-529780),1993736,(-13026),343437,568321,1142251,(-613628),9036800,(-595196),1032405,475129,86510,696011,12025856,(-500736),246004,648571,9241600,(-832402),2333617,(-832402),857190,1430189,(-214016),(-832402),12091392,(-543996),1117094,(-78848),1010319,(-832402),2335925,95870,2007834,0,(-94287),(-832402),14712832,(-832402),(-98383),1416374,1025631,123837,2562281,(-832402),766577,(-70656),3048656,(-832402),14123008,(-832402),(-22228),1553614,976704,122494,2971653,(-832402),10265600,568321],#[0,6189661,4562423,3732006,3486418,3740198,4592085,6263425,0,0,4004150,2763005,2124800,1933675,2128896,2780429,4041459,6286590,4576723,2762568,1754112,1290492,1164178,1294588,1762304,2788923,4612638,3732007,2124800,1290492,998290,915346,998290,1298684,2137088,3784979,3489536,1933675,1164178,915346,832402,915346,1164178,1941867,3542508,3740679,2128896,1294588,998290,915346,998290,1302780,2141185,3807507,4607389,2779557,1762304,1298684,1164178,1302780,1770497,2805912,4643304,6268728,4046210,2788487,2137088,1941867,2141184,2805912,4083519,0,0,6277915,4623938,3772790,3523266,3780982,4653600,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417847027543239922024447,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def allowedList : Array (List Cell) := #[[22,30,31,32,38,39,40,41,42,48,49,50,58],[21,22,23,29,33,38,42,47,57,58],[21,23,29,33,47,57],[20,24,43,56,60,67],[21,23,29,33,47,51,57,59],[11,12,13,14,15,19,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[21,23,29,33,47,51,57,59],[11,12,13,14,19,20,24,28,34,37,43,44,46,52,55,56,60,66,67,68,76],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[11,15,19,25,34,43,44,52,55,61,65,66,68,69,76],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[2,6,10,16,26,35,44,53,62,64,70,74,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77],[13,21,23,29,33,37,42,43,44,47,51,57,58,59,67,76],[2,6,10,16,18,26,27,36,45,54,62,64,70,74,75,76,77,78],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[10,16,26,35,44,53,55,61,64,70,74,75,76,77,78],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77],[11,15,19,25,34,44,52,55,61,65,66,68,69,76],[13,21,23,29,33,37,42,43,44,47,51,57,58,59,67,76],[1,2,6,7,17,18,26,27,36,45,54,62,63,74,75,76,77,78],[11,12,13,14,15,19,24,25,28,34,37,43,44,46,52,55,56,60,61,66,67,68,76],[3,4,5,11,15,19,25,27,34,35,36,44,45,52,55,61,65,68,69,75,76,77],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77],[2,6,10,16,18,26,27,36,45,54,62,64,70,74,75,76,77,78],[13,21,22,23,29,33,37,38,42,43,44,47,51,57,58,59,67,76],[79],[13,20,21,22,23,24,29,33,37,38,42,43,44,47,51,56,57,58,59,60,67,76],[2,3,4,5,6,10,16,26,27,35,36,44,45,62,64,70,75,76,77],[3,4,5,10,16,19,25,27,35,36,44,45,55,61,64,65,69,70,75,76,77],[11,12,14,15,19,25,34,35,44,52,55,61,65,66,68,69,76],[2,3,5,6,10,16,18,26,27,35,36,44,45,54,62,64,70,74,75,76,77,78],[72],[13,20,21,23,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77],[2,3,4,5,6,10,16,18,26,27,36,45,54,62,64,70,75,76,77],[71],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,7,17,26,35,44,45,53,62,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,16,26,35,44,45,53,61,62,64,70,75,76,77],[2,6,10,16,18,26,27,36,45,54,62,64,70,74,75,76,77,78],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[80],[21,23,29,33,47,51,57,59],[2,3,4,5,6,10,16,26,27,35,36,44,45,62,64,70,75,76,77],[11,12,13,14,15,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,3,4,5,6,10,16,26,35,44,45,53,62,64,70,75,76,77],[22,30,31,32,38,39,40,41,42,48,49,50,58],[1,7,17,26,35,44,53,62,63,73,74,75,76,77,78],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[1,2,6,7,16,17,18,26,27,36,45,54,62,63,74,75,76,77,78],[11,12,13,14,15,19,28,34,37,43,44,46,52,55,66,67,68,76],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50,58],[0],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,6,10,16,18,26,27,36,45,54,62,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,62,64,70,75,76,77],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[1,7,17,26,35,44,45,53,62,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[2,3,4,5,6,10,16,25,26,27,35,36,44,45,55,61,62,64,65,69,70,75,76,77],[12,14,19,20,24,28,34,37,43,44,46,52,55,56,60,66,68,76],[1,7,17,26,35,44,53,62,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[8],[22,30,31,32,38,39,40,41,42,48,49,50,58],[12,13,14,20,24,28,34,37,43,44,46,52,56,60,66,67,68,76],[2,6,10,16,18,26,27,36,45,54,62,64,70,74,75,76,77,78],[2,3,4,5,6,10,16,26,27,35,36,44,45,62,64,70,75,76,77],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[1,7,17,26,35,44,45,53,62,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50,58],[9],[3,4,5,11,15,19,25,27,35,36,44,45,55,61,65,69,75,76,77]]
def places(i:Cell):List Cell := allowedList[i.val]?.getD []
def occupied(i:Cell):Finset Cell := (places i).toFinset
def x0(s:Cell):ℤ := ((s.val/9:ℕ):ℤ)-4
def y0(s:Cell):ℤ := ((s.val%9:ℕ):ℤ)-4
theorem coordinates(s:Cell):x s=2*x0 s ∧ y s=2*y0 s:=by constructor <;> simp only [x,y,x0,y0] <;> ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain0: ∀k:Fin 9,∀s:Cell,chart.allows (tile 0 k) s=true → chart.row (tile 0 k)+chart.col s-chart.salary (tile 0 k) s ≤ 11807 → s∈places (tile 0 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain1: ∀k:Fin 9,∀s:Cell,chart.allows (tile 1 k) s=true → chart.row (tile 1 k)+chart.col s-chart.salary (tile 1 k) s ≤ 11807 → s∈places (tile 1 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain2: ∀k:Fin 9,∀s:Cell,chart.allows (tile 2 k) s=true → chart.row (tile 2 k)+chart.col s-chart.salary (tile 2 k) s ≤ 11807 → s∈places (tile 2 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain3: ∀k:Fin 9,∀s:Cell,chart.allows (tile 3 k) s=true → chart.row (tile 3 k)+chart.col s-chart.salary (tile 3 k) s ≤ 11807 → s∈places (tile 3 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain4: ∀k:Fin 9,∀s:Cell,chart.allows (tile 4 k) s=true → chart.row (tile 4 k)+chart.col s-chart.salary (tile 4 k) s ≤ 11807 → s∈places (tile 4 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain5: ∀k:Fin 9,∀s:Cell,chart.allows (tile 5 k) s=true → chart.row (tile 5 k)+chart.col s-chart.salary (tile 5 k) s ≤ 11807 → s∈places (tile 5 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain6: ∀k:Fin 9,∀s:Cell,chart.allows (tile 6 k) s=true → chart.row (tile 6 k)+chart.col s-chart.salary (tile 6 k) s ≤ 11807 → s∈places (tile 6 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain7: ∀k:Fin 9,∀s:Cell,chart.allows (tile 7 k) s=true → chart.row (tile 7 k)+chart.col s-chart.salary (tile 7 k) s ≤ 11807 → s∈places (tile 7 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain8: ∀k:Fin 9,∀s:Cell,chart.allows (tile 8 k) s=true → chart.row (tile 8 k)+chart.col s-chart.salary (tile 8 k) s ≤ 11807 → s∈places (tile 8 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306048543 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 128 129 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 84 85 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1720320 1720320 55 55 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 1720320 1720320 48 49 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := by decide +kernel
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 1720320 1720320 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := by decide +kernel
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := by decide +kernel
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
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
theorem genuinePhysicalCeiling(q:Board)(h30:q 29=79)(h36:q 35=72)(h40:q 39=71)(h48:q 47=80)(h60:q 59=0)(h72:q 71=8)(h80:q 79=9)(admissible:q 19 ∉ ({62}:Finset Cell)): DelacorteNinePhysical.physical q≤298875:=by
 have he : chart.frame.holds q := by
  intro i hi
  change i ∈ ({29,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h30
  · exact h36
  · exact h40
  · exact h48
  · exact h60
  · exact h72
  · exact h80
 have cap:=PublicNineGrid.originalBound chart freeChairs 298875 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=19 → v ∉ ({62}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem improvingBoardsUseOnlyThe1232GenuineEdges(q:Board)(pins:chart.frame.holds q)(extra:∀i,chart.extra i (q i)=true)(high:298864≤DelacorteNinePhysical.physical q): ∀i,q i∈occupied i:=by
 have allow:=fun i=>chart.permitted q pins extra i
 have physical:=DelacorteNinePhysical.scorePaysTheRealSalary q
 have sc:chart.scale=256:=rfl
 have row(j k:Fin 9):∀s:Cell,chart.allows (tile j k) s=true → chart.row (tile j k)+chart.col s-chart.salary (tile j k) s ≤ 11807 → s∈places (tile j k):=by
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
 have t:=singleChairToll chart q freeChairs (by decide) pins extra chairs menus allBills i
 rw [sc,total] at t
 have bound:chart.row i+chart.col (q i)-chart.salary i (q i) ≤ 11807:=by omega
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
 have hz:=row j k
 rw [e] at hz
 exact List.mem_toFinset.mpr (hz (q i) (allow i) bound)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [22,45,68]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-47577),0,(-47577),0,0,0,0,0,(-47577),0,0,0,(-47577),0,0,0,(-47576),0,0,0,0,(-51431),(-47576),(-47577),0,0,(-47577),0,0,0,(-47577),0,0,0,0,0,(-47577),(-51431),(-47577),0,0,0,0,0,0,0,(-47576),0,0,0,0,0,0,0,0,(-47577),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8497),0,0,0,(-8497),0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,(-299),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2),0,0,0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-49142),0,0,0,0,0,0,0,(-55648),0,(-59744),0,0,0,0,0,(-55648),0,0,0,(-63840),0,0,0,(-96718),0,0,0,0,(-79862),(-104910),(-651856),0,0,(-59744),0,0,0,(-67936),0,0,0,0,0,(-63840),(-79862),(-67936),0,0,0,0,0,0,0,(-104910),0,0,0,0,0,0,0,0,(-632614),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,4096,3734,0,0,0,0,0,0,(-8192),0,0,0,(-16384),0,0,0,4096,0,0,0,0,0,(-8192),0,0,3734,0,0,0,0,0,(-4458),(-264684),0,0,0,0,0,0,0,(-12288),0,0,0,(-16384),0,0,0,(-24576),0,0,0,0,0,(-8192),(-4458),(-12288),0,0,0,0,0,0,0,(-245442),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,(-16200),(-36864),0,0,0,(-45056),0,0,0,4096,0,0,0,0,0,(-8192),0,0,(-10602),0,0,0,0,0,(-18794),(-178668),0,0,0,0,0,0,0,(-12288),0,0,(-33188),(-45056),0,0,0,(-53248),0,0,0,0,0,(-8192),0,(-12288),0,0,0,0,0,0,0,(-159426),0,0,0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def globalFees(d:ℕ)(i s:Cell):ℤ := match d with
 | 23 => D23.extra i s
 | _ => 0
def globalDividend(d:ℕ):ℤ := match d with
 | 23 => 59384
 | _ => 0
def rowValues : Array ℤ := #[0,163840,233110,389010,278166,773925,288406,755705,648767,954526,327806,1963403,342545,966295,1275558,1306995,296423,1978095,339858,2117002,1298970,1058321,350198,2826139,819377,1175839,1400723,1974654,218774,9036800,237206,1864808,1307531,918912,1528413,12025856,331666,1078407,1480973,9241600,0,3166020,0,1689593,2262592,618386,0,12091392,288406,1949496,753554,1842721,0,3168328,928272,2840237,832402,738114,0,14712832,0,734018,2248777,1858034,956239,3394684,0,1598980,761746,3881059,0,14123008,0,810174,2386017,1809107,954896,3804056,0,10265600,1400723]
def seatValues : Array ℤ := #[0,5357258,3730020,2899604,2654016,2907796,3759682,5431022,0,0,3171747,1930602,1292398,1101272,1296494,1948027,3209056,5454187,3744320,1930166,921710,458090,331776,462186,929902,1956521,3780235,2899604,1292398,458090,165888,82944,165888,466282,1304686,2952576,2657134,1101272,331776,82944,0,82944,331776,1109464,2710106,2908277,1296494,462186,165888,82944,165888,470378,1308782,2975104,3774986,1947154,929902,466282,331776,470378,938094,1973509,3810901,5436325,3213807,1956085,1304686,1109464,1308782,1973509,3251116,0,0,5445512,3791535,2940387,2690864,2948579,3821197,0,0]
def ro(i:Cell):ℤ:=rowValues[i.val]?.getD 0
def co(s:Cell):ℤ:=seatValues[s.val]?.getD 0
theorem jointPhysicalTotal : (∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,chart.low d)-(∑d∈Icc 1 40,globalDividend d)=306036724:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
open Finset
def baseDigit : ℕ := 2^44
def bias : ℤ := 1000000000000
def digit (w k:ℕ):ℕ := (w/(baseDigit^k))%baseDigit
theorem digitAfter (w b k:ℕ):digit (w/(baseDigit^b)) k = digit w (b+k):=by
 simp only [digit,Nat.div_div_eq_div_mul,pow_add]
def checks : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
 | 0,_,_,_,_=>true
 | n+1,a,b,p,m=>decide (a%baseDigit+p≤b%baseDigit+m) && checks n (a/baseDigit) (b/baseDigit) p m
theorem checksSound {n a b p m:ℕ}(ok:checks n a b p m=true)(k:ℕ)(hk:k<n):
 digit a k+p ≤ digit b k+m:=by
 induction n generalizing a b k with
 | zero=>omega
 | succ n ih=>
  obtain ⟨now,later⟩:=Bool.and_eq_true_iff.mp ok
  cases k with
  | zero=>simpa only [digit,pow_zero,Nat.div_one] using of_decide_eq_true now
  | succ k=>
   have h:=ih later k (by omega)
   have slide (v:ℕ):digit (v/baseDigit) k=digit v (k+1):=by
    simpa only [pow_one,Nat.add_comm 1 k] using digitAfter v 1 k
   simpa only [slide] using h
structure Stripe where
 box:Rectangle
 rows:Array ℕ
def Stripe.row (r:Stripe)(j:ℕ):ℕ := r.rows[j]?.getD 0
def Stripe.rent (r:Stripe)(p:ℤ×ℤ):ℤ :=
 (digit (r.row (p.1-r.box.left).toNat) (p.2-r.box.bottom).toNat:ℤ)-bias
noncomputable def Stripe.book (r:Stripe):Book := ⟨r.box.book.loc,r.rent⟩
def testStripe (x y:Cell→ℤ)(w:Cell→Cell→ℤ)(i:Cell)(u v:Stripe)(j:ℕ)(s:Cell):Bool:=
 let dx:=u.box.left+x s-v.box.left
 let dy:=u.box.bottom+y s-v.box.bottom
 decide (0≤dx ∧ 0≤dy ∧ j+dx.toNat<v.box.width ∧ u.box.height+dy.toNat≤v.box.height) &&
 checks u.box.height (u.row j) ((v.row (j+dx.toNat))/(baseDigit^dy.toNat)) (w i s).toNat (-(w i s)).toNat
theorem packedTransfers(x y:Cell→ℤ)(w:Cell→Cell→ℤ)(S:Cell→Finset Cell)(i:Cell)(u v:Stripe)(ss:List Cell)
 (subset:∀s∈S i,s∈ss)(success:∀j:Fin u.box.width,ss.all (testStripe x y w i u v j.val)=true):
 transfers x y w S i u.book v.book:=by
 intro p hp s hs
 obtain ⟨j,k,rfl⟩:=u.box.represent hp
 have e:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (success j) s (subset s hs))
 obtain ⟨nx,ny,maxX,maxY⟩:=of_decide_eq_true e.1
 let dx:=u.box.left+x s-v.box.left
 let dy:=u.box.bottom+y s-v.box.bottom
 have hdx:0≤dx:=nx
 have hdy:0≤dy:=ny
 have rx:j.val+dx.toNat<v.box.width:=maxX
 have ry:u.box.height+dy.toNat≤v.box.height:=maxY
 have fx:(u.box.left+(j.val:ℤ)+x s-v.box.left).toNat=j.val+dx.toNat:=by dsimp [dx];omega
 have fy:(u.box.bottom+(k.val:ℤ)+y s-v.box.bottom).toNat=dy.toNat+k.val:=by dsimp [dy];omega
 have positive:=checksSound e.2 k.val k.isLt
 rw [digitAfter] at positive
 change digit (u.row j.val) k.val+(w i s).toNat ≤ digit (v.row (j.val+dx.toNat)) (dy.toNat+k.val)+(-(w i s)).toNat at positive
 have inside:v.box.within (shift x y (u.box.pos j k) s):=by
  dsimp [Rectangle.within,shift,Rectangle.pos]
  dsimp [dx,dy] at *
  omega
 refine ⟨v.box.memOfWithin inside,?_⟩
 change u.rent (u.box.pos j k)+w i s ≤ v.rent (shift x y (u.box.pos j k) s)
 simp only [Stripe.rent,Rectangle.pos,shift,add_sub_cancel_left,Int.toNat_natCast,fx,fy]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def band0 : Stripe := ⟨⟨0,0,1,1,#[]⟩,#[0xe8d4a51000]⟩
def band1 : Stripe := ⟨⟨(-3),(-3),8,8,#[]⟩,#[0x5f5e10000005f5e10000005f5e10000005f5e1000e8d4a4500a00005f5e10000005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e1000e8d4a426a000005f5e1000e8d4a436a000005f5e10000005f5e100,0x5f5e10000005f5e1000e8d4a416a000005f5e10000005f5e10000005f5e1000e8d4a436a000005f5e100,0xe8d49b1db00e8d4a376320e8d4a3d80a00005f5e10000005f5e10000005f5e10000005f5e1000e8d4a39632,0x5f5e10000005f5e1000e8d4a406a000005f5e10000005f5e10000005f5e1000e8d4a426a000005f5e100,0x5f5e10000005f5e10000005f5e1000e8d4a406a00e8d4a3d80a0e8d4a416a000005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e10000005f5e1000e8d4a3763200005f5e10000005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e10000005f5e1000e8d49b68da00005f5e10000005f5e10000005f5e100]⟩
def band2 : Stripe := ⟨⟨(-6),(-6),15,15,#[]⟩,#[0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a4500a0e8d4a45ea00e8d4a4600a0000bebc2000000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a426a00e8d4a435360e8d4a436a00e8d4a445360e8d4a446a00000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a4300a0e8d4a425360e8d4a426a00000bebc2000e8d4a436a00e8d4a445360e8d4a4600a0000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000e8d49b1db00e8d4a406a00e8d4a43ea00e8d4a416a00e8d4a3e80a0e8d4a3f6a00000bebc2000e8d4a436a00e8d4a45ea00e8d4a446a00000bebc2000000bebc200,0xbebc2000000bebc2000e8d49addb00e8d4a3f6a00e8d4a415360e8d4a4200a0e8d4a425360e8d4a416a00e8d4a3b80a0e8d4a426a00e8d4a435360e8d4a4500a0e8d4a445360e8d4a446a00000bebc200,0xbebc2000e8d49afdb00e8d4a356320e8d4a405360e8d4a3f6a00000bebc2000e8d4a406a00e8d4a425360e8d4a416a00e8d4a425360e8d4a426a00000bebc2000e8d4a436a00e8d4a445360e8d4a3a632,0xe8d49713c40e8d49f6c460e8d4a364c80e8d4a3e6a00000bebc2000e8d4a3c6a00e8d4a3980a0e8d4a4200a0e8d4a43ea00e8d4a4300a0e8d4a3b80a0e8d4a3f6a00000bebc2000e8d4a436a00e8d4a3a4c8,0xbebc2000e8d49aedb00e8d4a346320e8d4a3f5360e8d4a3e6a00e8d4a3b80a0e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a425360e8d4a416a00e8d4a3e80a0e8d4a426a00e8d4a435360e8d4a39632,0xbebc2000000bebc2000e8d49abdb00e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a3980a0e8d4a406a00e8d4a425360e8d4a416a00e8d4a425360e8d4a426a00000bebc200,0xbebc2000000bebc2000000bebc2000e8d49aedb00e8d4a3d6a00e8d4a3a80a0e8d4a3e6a00e8d4a3b80a0e8d4a3c6a00000bebc2000e8d4a406a00e8d4a3d80a0e8d4a416a00000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000e8d4975eee0e8d4a3d6a00e8d4a3f5360e8d4a3e6a00000bebc2000e8d4a3f6a00e8d4a415360e8d4a406a00000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49b38da0e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d49b68da0000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49b08da0e8d4a346320e8d4a364c80e8d4a356320e8d49b28da0000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49b38da0e8d49fb7700e8d49b48da0000bebc2000000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d497aa180000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc200]⟩
def band3 : Stripe := ⟨⟨(-9),(-9),22,22,#[]⟩,#[0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a4500a0e8d4a45ea00e8d4a4600a0e8d4a46ea00e8d4a4700a00011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a426a00e8d4a435360e8d4a436a00e8d4a445360e8d4a446a00e8d4a455360e8d4a456a00e8d4a420c200011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a4300a0e8d4a43ea00e8d4a4400a0e8d4a435360e8d4a436a00e8d4a445360e8d4a4600a0e8d4a46ea00e8d4a4700a0e8d4a4075800011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49b1db00e8d4a406a00e8d4a43ea00e8d4a416a00e8d4a44ea00e8d4a426a00e8d4a3f80a0e8d4a436a00e8d4a45ea00e8d4a446a00e8d4a46ea00e8d4a456a00e8d4a420c200011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49addb00e8d4a4100a0e8d4a415360e8d4a4200a0e8d4a42ea00e8d4a4300a0e8d4a435360e8d4a4400a0e8d4a435360e8d4a4500a0e8d4a45ea00e8d4a4600a0e8d4a455360e8d4a4700a0e8d4a4075800011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a3000e8d49afdb00e8d4a3e6a00e8d4a41ea00e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a425360e8d4a416a00e8d4a44ea00e8d4a426a00e8d4a435360e8d4a436a00e8d4a445360e8d4a446a00e8d4a46ea00e8d4a456a00e8d4a4075800011e1a300,0x11e1a30000011e1a30000011e1a3000e8d49abdb00e8d4a3d6a00e8d4a3f5360e8d4a4000a0e8d4a405360e8d4a3f6a00e8d4a3ad360e8d4a4200a0e8d4a43ea00e8d4a4300a0e8d4a44ea00e8d4a4400a0e8d4a3d7580e8d4a436a00e8d4a445360e8d4a4600a0e8d4a455360e8d4a456a00e8d4a366ea,0x11e1a30000011e1a3000e8d49addb00e8d4a336320e8d4a3e5360e8d4a3d6a00e8d4a40ea00e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a43ea00e8d4a416a00e8d4a435360e8d4a426a00e8d4a435360e8d4a436a00e8d4a45ea00e8d4a446a00e8d4a455360e8d4a3b632,0x11e1a3000e8d49843c40e8d4a09c460e8d4a344c80e8d4a3c6a00e8d4a3e5360e8d4a3f00a0e8d4a3f5360e8d4a4000a0e8d4a41ea00e8d4a4100a0e8d4a415360e8d4a4200a0e8d4a425360e8d4a4300a0e8d4a44ea00e8d4a4400a0e8d4a435360e8d4a4500a0e8d4a445360e8d4a446a00e8d4a3b4c8,0xe8d49459d80e8d49cb25a0e8d4a0aadc0e8d4a326320e8d4a3d5360e8d4a3c6a00e8d4a3980a0e8d4a3d6a00e8d4a40ea00e8d4a3f5360e8d4a41ea00e8d4a3f6a00e8d4a3c80a0e8d4a406a00e8d4a42ea00e8d4a416a00e8d4a43ea00e8d4a426a00e8d4a3f80a0e8d4a436a00e8d4a445360e8d4a3a632,0x11e1a3000e8d49833c40e8d4a08c460e8d4a334c80e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3f00a0e8d4a40ea00e8d4a4000a0e8d4a405360e8d4a3f6a00e8d4a415360e8d4a4200a0e8d4a43ea00e8d4a4300a0e8d4a435360e8d4a426a00e8d4a435360e8d4a436a00e8d4a3a4c8,0x11e1a30000011e1a3000e8d49abdb00e8d4a316320e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a425360e8d4a416a00e8d4a425360e8d4a426a00e8d4a435360e8d4a39632,0x11e1a30000011e1a30000011e1a3000e8d49a8db00e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a37d360e8d4a3f00a0e8d4a40ea00e8d4a4000a0e8d4a41ea00e8d4a4100a0e8d4a3a7580e8d4a406a00e8d4a425360e8d4a416a00e8d4a425360e8d4a426a00e8d4a3148e,0x11e1a30000011e1a30000011e1a30000011e1a3000e8d49abdb00e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a415360e8d4a416a00e8d4a3a4fc00011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49a8db00e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a415360e8d4a406a00e8d4a394fc00011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49b08da0e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3980a0e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a405360e8d4a3f6a00e8d4a384fc00011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49ad8da0e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3d6a00e8d4a3f5360e8d4a3e6a00e8d4a374fc0e8d49ae73600011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49b08da0e8d4a3a6a00e8d4a3c5360e8d4a3b6a00e8d4a3d5360e8d4a3c6a00e8d4a3e5360e8d4a3d6a00e8d4a2d48e0e8d49aa73600011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49ad8da0e8d4a316320e8d4a334c80e8d4a326320e8d4a344c80e8d4a336320e8d49f35cc0e8d49ac73600011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49b08da0e8d4a0d7700e8d4a0f6060e8d4a0e7700e8d49b28da0e8d497287400011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d498ca180e8d49d48ae0e8d498da1800011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4953b5600011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem edge0row0 : (places 22).all (testStripe x0 y0 fees 22 band0 band1 0)=true:=by decide +kernel
theorem edge0 : transfers x0 y0 fees occupied 22 band0.book band1.book := by
 apply packedTransfers _ _ _ _ _ _ _ (places 22) (by intro s h; simpa [occupied] using h)
 intro j
 change Fin 1 at j
 fin_cases j
 · exact edge0row0
theorem edge1row0 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 0)=true:=by decide +kernel
theorem edge1row1 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 1)=true:=by decide +kernel
theorem edge1row2 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 2)=true:=by decide +kernel
theorem edge1row3 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 3)=true:=by decide +kernel
theorem edge1row4 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 4)=true:=by decide +kernel
theorem edge1row5 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 5)=true:=by decide +kernel
theorem edge1row6 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 6)=true:=by decide +kernel
theorem edge1row7 : (places 45).all (testStripe x0 y0 fees 45 band1 band2 7)=true:=by decide +kernel
theorem edge1 : transfers x0 y0 fees occupied 45 band1.book band2.book := by
 apply packedTransfers _ _ _ _ _ _ _ (places 45) (by intro s h; simpa [occupied] using h)
 intro j
 change Fin 8 at j
 fin_cases j
 · exact edge1row0
 · exact edge1row1
 · exact edge1row2
 · exact edge1row3
 · exact edge1row4
 · exact edge1row5
 · exact edge1row6
 · exact edge1row7
theorem edge2row0 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 0)=true:=by decide +kernel
theorem edge2row1 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 1)=true:=by decide +kernel
theorem edge2row2 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 2)=true:=by decide +kernel
theorem edge2row3 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 3)=true:=by decide +kernel
theorem edge2row4 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 4)=true:=by decide +kernel
theorem edge2row5 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 5)=true:=by decide +kernel
theorem edge2row6 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 6)=true:=by decide +kernel
theorem edge2row7 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 7)=true:=by decide +kernel
theorem edge2row8 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 8)=true:=by decide +kernel
theorem edge2row9 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 9)=true:=by decide +kernel
theorem edge2row10 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 10)=true:=by decide +kernel
theorem edge2row11 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 11)=true:=by decide +kernel
theorem edge2row12 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 12)=true:=by decide +kernel
theorem edge2row13 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 13)=true:=by decide +kernel
theorem edge2row14 : (places 68).all (testStripe x0 y0 fees 68 band2 band3 14)=true:=by decide +kernel
theorem edge2 : transfers x0 y0 fees occupied 68 band2.book band3.book := by
 apply packedTransfers _ _ _ _ _ _ _ (places 68) (by intro s h; simpa [occupied] using h)
 intro j
 change Fin 15 at j
 fin_cases j
 · exact edge2row0
 · exact edge2row1
 · exact edge2row2
 · exact edge2row3
 · exact edge2row4
 · exact edge2row5
 · exact edge2row6
 · exact edge2row7
 · exact edge2row8
 · exact edge2row9
 · exact edge2row10
 · exact edge2row11
 · exact edge2row12
 · exact edge2row13
 · exact edge2row14
theorem terminalSalary : ∀p∈band3.book.loc,83958+band3.book.cap p ≤ 22528*(p.1^2+p.2^2):=by
 intro p h
 obtain ⟨j,k,rfl⟩:=band3.box.represent h
 have all:∀j:Fin 22,∀k:Fin 22,83958+band3.rent (band3.box.pos j k) ≤ 22528*((band3.box.pos j k).1^2+(band3.box.pos j k).2^2):=by decide +kernel
 exact all j k
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 83958+(donors.map (fun i=>fees i (q i))).sum ≤ 22528*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have path:PrefixChain x0 y0 fees occupied donors band0.book band3.book:=
  PrefixChain.cons edge0 (PrefixChain.cons edge1 (PrefixChain.cons edge2 (PrefixChain.nil band3.book)))
 apply genuineTwoDimensionalDividend path q held (0,0) _ 83958 22528 terminalSalary
 constructor
 · exact band0.box.memOfWithin (by decide +kernel)
 · decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 23+59384+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 23:=by
 have shape:labels 23=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 23 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 23 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 23 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 23 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 23 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 23) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 23 chart.scale (chart.low 23) 59384 22528 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 23+59384=83958:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.D23
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner0: ∀k:Fin 9,(places (tile 0 k)).all (fun s=>decide (chart.salary (tile 0 k) s ≤ ro (tile 0 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 0 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner1: ∀k:Fin 9,(places (tile 1 k)).all (fun s=>decide (chart.salary (tile 1 k) s ≤ ro (tile 1 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 1 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner2: ∀k:Fin 9,(places (tile 2 k)).all (fun s=>decide (chart.salary (tile 2 k) s ≤ ro (tile 2 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 2 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner3: ∀k:Fin 9,(places (tile 3 k)).all (fun s=>decide (chart.salary (tile 3 k) s ≤ ro (tile 3 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 3 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner4: ∀k:Fin 9,(places (tile 4 k)).all (fun s=>decide (chart.salary (tile 4 k) s ≤ ro (tile 4 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 4 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner5: ∀k:Fin 9,(places (tile 5 k)).all (fun s=>decide (chart.salary (tile 5 k) s ≤ ro (tile 5 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 5 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner6: ∀k:Fin 9,(places (tile 6 k)).all (fun s=>decide (chart.salary (tile 6 k) s ≤ ro (tile 6 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 6 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner7: ∀k:Fin 9,(places (tile 7 k)).all (fun s=>decide (chart.salary (tile 7 k) s ≤ ro (tile 7 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 7 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner8: ∀k:Fin 9,(places (tile 8 k)).all (fun s=>decide (chart.salary (tile 8 k) s ≤ ro (tile 8 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 8 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem noRecordPossibleOnTheActualMissing20Domain(q:Board)(held:chart.frame.holds q)(extra:∀i,chart.extra i (q i)=true):DelacorteNinePhysical.physical q≤298863:=by
 by_contra! contra
 have hi:298864≤DelacorteNinePhysical.physical q:=by omega
 have within:=improvingBoardsUseOnlyThe1232GenuineEdges q held extra hi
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
  · exact D23.trueBankFromThisDonor q held within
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

theorem missing20Bound(q:Board)(b:q 29=79)(c:q 35=72)(d:q 39=71)(e:q 47=80)(f:q 59=0)(g:q 71=8)(h:q 79=9)(miss:q 19 ∉ ({62}:Finset Cell)):DelacorteNinePhysical.physical q ≤ 298863 := by
 have fr : chart.frame.holds q := by
  intro i hi
  change i∈({29,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
 apply noRecordPossibleOnTheActualMissing20Domain q fr
 intro i
 have all:∀u v:Cell,(u=19 → v ∉ ({62}:Finset Cell)) → chart.extra u v=true:=by decide +kernel
 apply all
 rintro rfl
 exact miss
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired
end
section
namespace TwoActualPrintedOwnerExclusionsAtTheThirdPerpendicularRecord
def target:Prop:=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=79 → w 39=71 → w 47=80 → 298864 ≤ score q →
    w 19=62 ∧ (w 23=18 ∨ w 23=54)

theorem proved : target := by
 intro q a0 b0 c0
 let w:=q.trans finProdFinEquiv
 change w 35=72 → w 29=79 → w 39=71 → w 47=80 → 298864≤OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ (w 23=18 ∨ w 23=54)
 intro d t f v hi
 have a:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a0];decide
 have b:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b0];decide
 have c:w 79=9:=by change finProdFinEquiv (q 79)=9;rw [c0];decide
 have h:298864≤ElevenPhysicalPinsNearBoard.DelacorteNinePhysical.physical w:=by
  change 298864≤ElevenPhysicalPinsNearBoard.DelacorteNinePhysical.physical (q.trans finProdFinEquiv)
  rw [ElevenPhysicalPinsNearBoard.DelacorteNinePhysical.unflatten];exact hi
 have e:w 19=62:=by
  by_contra miss
  have inad:w 19 ∉ ({62}:Finset (Fin 81)):=by simpa only [Finset.mem_singleton] using miss
  have bo:=ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom4MissingRequiredTwentyAt62.Paired.missing20Bound w t d f v a b c inad
  omega
 refine ⟨e,?_⟩
 by_contra! miss
 have inad:w 23 ∉ ({18,54}:Finset (Fin 81)):=by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro miss.1 miss.2
 have bo:=ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrinted24With20FixedInRegisteredPerpendicularRoom4.genuinePhysicalCeiling w e t d f v a b c inad
 omega
end TwoActualPrintedOwnerExclusionsAtTheThirdPerpendicularRecord
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1.H4 := TwoActualPrintedOwnerExclusionsAtTheThirdPerpendicularRecord.proved
