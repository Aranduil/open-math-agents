import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1
/- Two genuine original 9 by 9 grid upper bounds: all placements with 20 off 62 score at most 298855; with 20 fixed, one three-owner divisor bill excludes all placements with 24 off 18 at score 298864. Credit: @damred with OpenAI. -/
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
def frame : Frame := ⟨{29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,0,0,0,0,0,72,0,0,0,80,0,0,0,0,0,0,0,79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0]⟩
def freeChairs : ℕ := 597379360083010119531774
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,19,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[29,35,39,47,59,71,79],#[33,0,33,1,33,2,33,3,33,4,33,5,33,6,33,7,33,8,33,9,33,10,33,11,33,12,33,13,33,33,33,14,33,15,33,33,33,16,33,33,33,17,33,18,33,19,33,33,33,20,33,21,33,22,33,23,33,24,33,33,33,25,33,26,33,27,33,28,33,29,33,33,33,30,33,31,33,32,33,33,33]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12],#[(-12),(-9),(-6),(-3),0,3,6,9,12]],(-256),(-12),2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-258),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[29,35,47,59,71],#[22,22,0,22,22,1,22,22,2,22,22,3,22,22,4,22,22,5,22,22,6,22,22,7,22,22,8,22,22,22,22,22,9,22,22,22,22,22,10,22,22,11,22,22,12,22,22,22,22,22,13,22,22,14,22,22,15,22,22,22,22,22,16,22,22,17,22,22,18,22,22,22,22,22,19,22,22,20,22,22,21]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)],#[740,555,370,185,0,(-185),(-370),(-555),(-740)]],(-170),555,2^60⟩ ⟨dn3,true,#[#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)],#[760,570,380,190,0,(-190),(-380),(-570),(-760)]],(-170),570,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,19,23,27,31,43,51,55,63,67,75],#[35,39,47,59,71,79],#[14,14,14,0,14,14,14,1,14,14,14,2,14,14,14,3,14,14,14,4,14,14,14,5,14,14,14,6,14,14,14,7,14,14,14,14,14,14,14,14,14,14,14,8,14,14,14,14,14,14,14,9,14,14,14,10,14,14,14,14,14,14,14,11,14,14,14,12,14,14,14,14,14,14,14,13,14,14,14,14,14]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348],#[(-5348),(-4011),(-2674),(-1337),0,1337,2674,4011,5348]],(-110),(-1337),2^60⟩ ⟨dn4,true,#[#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092]],(-114),1523,2^60⟩
def dn5 : Donors := ⟨#[4,9,14,19,24,34,44,49,54,64,69,74],#[29,39,59,79],#[12,12,12,12,0,12,12,12,12,1,12,12,12,12,2,12,12,12,12,3,12,12,12,12,4,12,12,12,12,12,12,12,12,12,5,12,12,12,12,12,12,12,12,12,6,12,12,12,12,7,12,12,12,12,8,12,12,12,12,12,12,12,12,12,9,12,12,12,12,10,12,12,12,12,11,12,12,12,12,12,12]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080]],(-96),0,2^60⟩ ⟨dn5,true,#[#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056]],(-96),0,2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092],#[(-6092),(-4569),(-3046),(-1523),0,1523,3046,4569,6092]],(-58),(-4569),2^60⟩ ⟨dn6,true,#[#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084],#[(-6084),(-4563),(-3042),(-1521),0,1521,3042,4563,6084]],(-58),(-4563),2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080],#[(-6080),(-4560),(-3040),(-1520),0,1520,3040,4560,6080]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056],#[(-6056),(-4542),(-3028),(-1514),0,1514,3028,4542,6056]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,0,26171,0,0,0,26902,0,133281],#[0,777,0,0,0,7469,0,0,0],#[0,84760,0,135057,0,126295,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,25065,0,0,0,0,0,0,0],#[0,0,0,0,9522,0,0,0,0]],(-46),0,2^60⟩ ⟨dn8,true,#[#[0,(-198),14019,(-582),9885,(-974),14019,(-1358),157279],#[0,20009,(-388),4114,(-780),(-974),(-1164),3004,(-1556)],#[0,(-190),(-384),(-582),(-776),435866,(-1164),(-1358),(-1552)],#[0,(-190),(-384),(-582),(-776),(-970),(-1164),(-1358),(-1556)],#[0,(-194),(-392),(-582),(-776),(-974),(-1168),20980,(-1556)],#[0,(-190),(-384),(-582),32399,(-970),(-1164),(-1358),(-1556)]],(-34),(-3310),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168],#[(-5168),(-3876),(-2584),(-1292),0,1292,2584,3876,5168]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156],#[(-5156),(-3867),(-2578),(-1289),0,1289,2578,3867,5156]],(-56),0,2^60⟩
def dn10 : Donors := ⟨#[9,19,49,69],#[29,39,59,79],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-1712),(-218),11449,2923,11085,5911,7406,25816],#[0,289000,152040,131663,120623,43892,221712,7406,8900],#[0,(-1712),(-218),1276,2847,4417,5911,8925,8900],#[0,1494,3065,4635,531936,7624,9118,10612,8900]],(-32),14593,2^60⟩ ⟨dn10,true,#[#[0,1709,3418,15786,42647,15419,10026,11735,80420],#[0,394590,262187,213026,178956,81721,10026,11735,15831],#[0,1709,10206,6056,38805,5930,10026,12664,14373],#[0,2638,6734,395227,514947,11861,10954,12664,14373]],(-32),27816,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144],#[(-6144),(-4608),(-3072),(-1536),0,1536,3072,4608,6144]],(-56),0,2^60⟩ ⟨dn11,true,#[#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684],#[(-6684),(-5013),(-3342),(-1671),0,1671,3342,5013,6684]],(-56),0,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,23142,25811,5616,27526,16512,36707,37550,41646],#[0,8750,21038,25134,239445,36030,31934,37550,41646]],(-16),41646,2^60⟩ ⟨dn12,true,#[#[0,303927,316744,284151,299418,284286,327463,315392,327680],#[0,108808,218853,473178,660670,266240,689103,836235,866794]],(-18),331776,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,20644,3046,7394,6091,10465,9137,26779,505464],#[0,1523,3046,30659,6091,7614,9137,10660,12183],#[0,1523,40669,55983,121796,41395,9137,10660,12183],#[0,1523,3046,4568,19624,7614,9137,10660,12183],#[0,1523,3046,14715,41587,14358,9188,10660,29073],#[0,1523,61179,4568,16856,7614,9137,10660,12183]],(-48),36547,2^60⟩ ⟨dn13,true,#[#[0,23362,3933,8299,8793,11327,10026,29455,523012],#[0,2663,4861,7059,8793,37415,14725,13152,15350],#[0,(-451),32331,4410,6608,8342,10543,10503,12701],#[0,2199,4861,7059,19377,8291,10954,13615,15350],#[0,2198,3933,16301,43161,15933,10540,12224,45514],#[0,477,103602,4410,6608,9270,10954,10503,12701]],(-48),39360,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,7604,9525,21192,48061,20828,15655,16798,70317],#[0,9027,8062,15666,89777,41148,21167,22310,19235],#[0,3900,9525,170132,17587,180274,21167,18091,20698],#[0,10875,8062,134745,201530,20024,21167,22310,19235],#[0,4162,162840,411046,17587,20024,21167,22310,19235]],(-40),56056,2^60⟩ ⟨dn14,true,#[#[0,7896,9956,22324,14076,21956,16640,17922,51212],#[0,1282,7426,11238,14076,15358,16640,27517,19204],#[0,1282,7426,11238,224691,127643,16640,17922,19204],#[0,2838,6650,12794,238444,15358,16640,17922,20760],#[0,1282,7426,11238,14076,15358,21502,17922,19204]],(-40),52484,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,15841,11090,18191,14820,23012,17972,26164,17972],#[0,11451,6872,62646,113279,64883,17972,26164,21124],#[0,14398,11100,19292,17972,26164,17972,26164,21124]],(-26),44136,2^60⟩ ⟨dn15,true,#[#[0,17477,12867,18734,11683,21928,20312,28644,29723],#[0,33921,(-1184),52485,96664,53101,10497,46830,9313],#[0,17048,(-1184),51720,104974,49761,10498,29596,9313]],(-24),20995,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,8192,13727,15054,13726,12396,20588,19260,17930],#[0,8192,6862,15054,55409,12396,20588,19260,17930],#[0,8192,6862,15054,20588,12396,20588,23135,17930]],(-22),32984,2^60⟩ ⟨dn16,true,#[#[0,(-308),24794,10900,10592,18784,32218,26668,29685],#[0,8192,7884,10900,19092,18784,26976,29993,29685],#[0,8192,7884,10900,19092,18784,26976,29993,29685]],(-26),48468,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,55751,9854,7944,12906,11015,15932,61886,597916],#[0,4917,3052,7988,12906,11015,15977,14067,44860],#[0,4892,38755,7963,18108,11015,45586,14042,163184],#[0,4962,41961,7988,24372,11059,53591,25694,19003]],(-32),37962,2^60⟩ ⟨dn17,true,#[#[0,55791,9862,7979,12929,11008,15951,61884,612785],#[0,4944,3060,7979,12923,11001,15951,14068,32489],#[0,4912,10603,7979,18112,11014,17458,14036,178055],#[0,4950,21334,7979,12929,11136,49047,20870,18986]],(-32),37966,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,260,(-13126),(-2952),33339,(-728),(-2051),14935,21079],#[0,16986,34087,177964,17887,28061,34205,28061,21079]],(-16),21079,2^60⟩ ⟨dn18,true,#[#[0,(-6144),(-23768),(-13119),16718,(-12516),(-12112),6726,6676],#[0,12644,18788,169993,236694,24300,30444,24300,6676]],(-16),6676,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,22421,3027,7375,6091,10446,9118,28555,507241],#[0,4372,7150,7398,10191,10463,13241,13489,17352],#[0,2778,12057,5843,10176,8893,25018,11934,103733],#[0,248,3065,7398,6091,10439,13196,13489,12183]],(-32),28449,2^60⟩ ⟨dn19,true,#[#[0,22269,2859,7225,5924,10254,8953,28363,521919],#[0,717,3194,3758,6223,6810,9288,9669,25851],#[0,547,10038,3599,21924,6641,23464,9669,130348],#[0,382,3029,3809,6070,6605,9122,9669,11981]],(-32),22197,2^60⟩
def bank20 : Tariff := .one ⟨#[39,59,79],(-6),(-8)⟩ 19
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,37113,72353,115201,109782,120022,79235,47360,17972],#[0,32517,72740,100652,344556,100652,71264,39389,21130],#[0,32647,68135,115179,163764,117415,79235,47360,21130]],(-24),130912,2^60⟩ ⟨dn21,true,#[#[0,45032,80489,115743,106644,118938,87857,56200,29723],#[0,13868,62690,235190,106644,118938,64231,35412,6727],#[0,67306,57492,105012,147143,105628,69173,80214,6727]],(-24),113371,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,10240,40886,64824,74669,64429,46952,19262,33361],#[0,20122,86008,53327,70944,63829,96114,33344,8422],#[0,23543,62491,64429,74669,260799,53589,25900,19524]],(-24),83091,2^60⟩ ⟨dn22,true,#[#[0,9693,40413,64913,71337,64232,46395,18780,44346],#[0,57377,96146,61644,72474,61097,105502,66798,23523],#[0,5701,52756,233007,319229,229966,50857,23242,8540]],(-24),79877,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,34085,3050,1262,12884,4301,9128,40220,561913],#[0,(-7460),3071,1647,(-684),4323,9150,567,235537],#[0,(-8583),25898,1252,(-716),4301,32729,567,149532]],(-24),4868,2^60⟩ ⟨dn23,true,#[#[0,34080,3035,1242,12863,4271,9092,40173,576738],#[0,(-7453),3029,1640,(-706),4300,9122,530,250375],#[0,(-8592),7339,1236,(-742),4271,14194,530,164374]],(-24),4800,2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],0,14⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,7610,29404,14809,29394,14452,35546,8556,112986],#[0,14584,19649,29877,63660,31181,29036,25285,10344],#[0,14584,1304,66024,125413,63973,10701,25285,10344]],(-24),39737,2^60⟩ ⟨dn25,true,#[#[0,1506,23512,7206,21778,6838,30119,932,120238],#[0,14572,5154,25634,21778,28573,21411,23119,7727],#[0,14572,2939,23419,21778,28573,8094,22667,7727]],(-24),29504,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,9375,46239,61377,73665,91906,52356,18474,16442],#[0,56017,62480,54388,66676,64644,72637,69315,9452],#[0,15138,52002,298651,73665,64644,97841,18474,19355]],(-24),83117,2^60⟩ ⟨dn26,true,#[#[0,9497,45896,85498,67796,60984,48696,18120,24966],#[0,13525,70803,59421,67796,60984,80750,21557,21270],#[0,(-350),36049,362220,474602,60984,48696,18120,11308]],(-24),79104,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,44869,73844,92276,93228,97552,81635,56480,22568],#[0,953,29928,74796,326460,235685,40885,22774,22568],#[0,44869,74696,92276,93228,97552,82487,56480,22568]],(-24),115796,2^60⟩ ⟨dn27,true,#[#[0,45190,74380,92812,87305,96457,82650,57709,31525],#[0,(-5507),43541,68873,87305,215170,43541,22374,31525],#[0,44338,74380,92812,87305,96457,82650,56857,31525]],(-24),118830,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-12288),(-33475),(-24987),(-60986),(-48698),(-36410),(-12254),34],#[0,24156,36444,48732,61020,165225,33509,37799,34]],(-16),34,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-43865),(-31302),(-2673),(-35655),(-43096),(-28161),(-15873)],#[0,14934,27222,160523,7494,158118,27991,15703,(-15873)]],(-16),(-15874),2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,78510,37,(-25627),(-20475),(-22556),6116,84645,678018],#[0,78529,107201,144477,133792,147150,113280,84645,391295]],(-16),113317,2^60⟩ ⟨dn29,true,#[#[0,78510,4,(-25634),(-20491),(-22605),6093,84604,692849],#[0,78510,107209,144447,133767,147102,113302,84604,406129]],(-16),113275,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],(-2),0⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,58030,37,(-27675),(-18427),(-24604),6116,64165,628866],#[0,58049,88769,119901,113312,122574,94848,64165,342143]],(-16),94885,2^60⟩ ⟨dn31,true,#[#[0,58030,4,(-27682),(-18443),(-24653),6093,64124,643697],#[0,58030,88777,119871,113287,122526,94870,64124,356977]],(-16),94843,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,11669,28053,25580,16664,33048,30575,23036,2777],#[0,(-16384),(-27798),(-30272),(-13888),(-22803),(-25276),(-8892),2777]],(-16),2776,2^60⟩ ⟨dn32,true,#[#[0,14492,29062,30276,47067,25575,26790,13306,0],#[0,(-13306),(-26790),(-25575),(-41959),(-30276),(-29062),(-14492),0]],(-16),0,2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20480),(-25601),(-71417),(-68660),(-66628),(-18783),1697,22177],#[0,20480,68325,279465,368760,93594,87329,42657,22177]],(-16),22177,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-28075),(-72852),(-76693),(-69971),(-21257),(-777),28470],#[0,20480,69195,89675,96396,92555,81221,40183,19703]],(-16),19703,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-30348),(-21253),2218,(-21604),(-31065),(-14681),1703],#[0,16384,32768,23307,21979,25046,32051,18087,1703]],(-16),1703,2^60⟩ ⟨dn34,true,#[#[0,(-16384),(-30120),(-13773),(-17589),(-14135),(-30346),(-7242),9142],#[0,23105,55041,23277,26732,22916,39263,25526,9142]],(-16),9142,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-22443),(-67103),(-51698),(-65691),(-12992),(-12337),12239],#[0,24576,53354,77930,63937,476132,198413,36815,12239]],(-16),12239,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-26079),(-71687),(-62740),(-71903),(-16060),(-14161),10415],#[0,24576,212479,82318,73155,461348,204201,34991,10415]],(-16),10415,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,0⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,24,4373,(-14365),7444,6116,42999,521684],#[0,36883,73760,88528,94228,91202,79838,42999,234961]],(-16),79862,2^60⟩ ⟨dn37,true,#[#[0,36864,0,4366,(-14381),7395,6093,42957,536514],#[0,36864,75823,88498,94202,91153,81917,42957,249794]],(-16),79821,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-16354),(-31709),(-14776),(-29848),(-10356),(-25592),(-7160),11272],#[0,18432,36864,24278,52929,26048,42981,27626,11272]],(-16),11272,2^60⟩ ⟨dn38,true,#[#[0,(-14127),(-29047),(-10615),(-29047),(-7825),(-22399),(-3967),14465],#[0,18432,36864,25080,43512,25080,46811,28591,14465]],(-16),14464,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-49152),(-122880),(-174160),(-100432),4728,(-2128),22448],#[0,24576,98304,172032,502184,416564,120752,47024,22448]],(-16),22448,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-72505),(-66632),(-70214),(-4469),(-5801),18775],#[0,24576,64414,88990,85407,388546,161227,43351,18775]],(-16),18775,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[1308246,1472086,1539157,1694945,1585243,2063593,1595483,2062815,1941640,2250987,1616260,3314639,1642114,2266917,2571874,2602751,1607629,3240571,1641021,3416111,2634068,2352821,1604329,4191212,2120668,2478267,2716719,3267118,1523240,9036800,1541672,3185386,2586071,2218342,2826217,12025856,1635160,2378853,2772891,11829248,1308246,4461583,1308246,2989726,3549913,1919757,1308246,9446400,1595483,3245391,2062077,3142568,1308246,4455156,2214794,4156237,2137510,2046148,1308246,14712832,1308246,2042052,3567629,3129535,2254746,4676880,1308246,2897520,2062339,5190450,1308246,14123008,1308246,2112393,3683480,3106797,2241418,5096159,1308246,10265600,2716719],#[0,4058390,2433810,1600710,1350247,1606553,2455945,4113646,0,0,1880316,631827,(-10700),(-202628),(-8045),644493,1908904,4128365,2444481,631621,(-381759),(-847396),(-976470),(-844367),(-375665),650733,2472114,1600201,(-10682),(-847391),(-1142358),(-1225302),(-1142358),(-841333),(-2701),1640516,1353429,(-202612),(-976470),(-1225302),(-1308246),(-1225302),(-976470),(-196519),1393744,1607692,(-8002),(-844351),(-1142358),(-1225302),(-1142358),(-838262),(-19),1656769,2466091,643843,(-375668),(-841317),(-976463),(-838289),(-369574),662954,2493723,4117904,1910794,650084,(-2659),(-196493),1,662824,1939379,0,0,4123108,2475959,1632139,1378898,1637980,2498091,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417847027543239922024447,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306027960 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 2520 0 128 129 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-155400) (-159600) 85 85 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1123080 1279320 55 57 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 1276800 1271760 48 48 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 1279320 1277640 29 29 (by decide +kernel)
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 1276800 1271760 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
open Finset PublicNineGrid
private theorem pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 1085280 1082760 28 28 (by decide +kernel)
private theorem pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
private theorem pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := acceptsTheOriginalBank _ _ _ _ _ 1290240 1403640 28 28 (by decide +kernel)
private theorem pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
theorem band2 : paidDivisorPage chart freeChairs 2=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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
theorem genuinePhysicalCeiling(q:Board)(h30:q 29=71)(h36:q 35=72)(h40:q 39=80)(h48:q 47=79)(h60:q 59=0)(h72:q 71=8)(h80:q 79=9)(admissible:q 19 ∉ ({62}:Finset Cell)): DelacorteNinePhysical.physical q≤298855:=by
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
 have cap:=PublicNineGrid.originalBound chart freeChairs 298855 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=19 → v ∉ ({62}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
def frame : Frame := ⟨{19,29,35,39,47,59,71,79},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,71,0,0,0,0,0,72,0,0,0,80,0,0,0,0,0,0,0,79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0]⟩
def freeChairs : ℕ := 597374748396991692143870
def dn2 : Donors := ⟨#[1,3,5,7,9,11,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[19,29,35,39,47,59,71,79],#[32,0,32,1,32,2,32,3,32,4,32,5,32,6,32,7,32,8,32,32,32,9,32,10,32,11,32,12,32,32,32,13,32,14,32,32,32,15,32,32,32,16,32,17,32,18,32,32,32,19,32,20,32,21,32,22,32,23,32,32,32,24,32,25,32,26,32,27,32,28,32,32,32,29,32,30,32,31,32,32,32]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936],#[(-936),(-702),(-468),(-234),0,234,468,702,936]],(-244),(-1404),2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-242),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,11,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[29,35,47,59,71],#[22,22,0,22,22,1,22,22,2,22,22,3,22,22,4,22,22,5,22,22,6,22,22,7,22,22,8,22,22,22,22,22,9,22,22,22,22,22,10,22,22,11,22,22,12,22,22,22,22,22,13,22,22,14,22,22,15,22,22,22,22,22,16,22,22,17,22,22,18,22,22,22,22,22,19,22,22,20,22,22,21]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)],#[2704,2028,1352,676,0,(-676),(-1352),(-2028),(-2704)]],(-170),2028,2^60⟩ ⟨dn3,true,#[#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)],#[348,261,174,87,0,(-87),(-174),(-261),(-348)]],(-170),261,2^60⟩
def dn4 : Donors := ⟨#[3,7,11,15,23,27,31,43,51,55,63,67,75],#[19,35,39,47,59,71,79],#[13,13,13,0,13,13,13,1,13,13,13,2,13,13,13,3,13,13,13,13,13,13,13,4,13,13,13,5,13,13,13,6,13,13,13,13,13,13,13,13,13,13,13,7,13,13,13,13,13,13,13,8,13,13,13,9,13,13,13,13,13,13,13,10,13,13,13,11,13,13,13,13,13,13,13,12,13,13,13,13,13]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-98),(-6144),2^60⟩ ⟨dn4,true,#[#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192],#[(-8192),(-6144),(-4096),(-2048),0,2048,4096,6144,8192]],(-98),(-6144),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684]],(-84),(-4842),2^60⟩ ⟨dn5,true,#[#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076]],(-80),(-8076),2^60⟩
def dn6 : Donors := ⟨#[5,11,17,23,41,53,65,77],#[29,35,47,59,71],#[8,8,8,8,8,0,8,8,8,8,8,1,8,8,8,8,8,2,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7,8,8,8]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[0,2350,26435,8773,11984,14032,37889,19292,162623],#[0,2048,5259,7307,10519,13730,112331,19292,21340],#[0,12021,6423,9634,11984,14894,17244,19292,22503],#[0,3211,6423,8773,11682,14032,16080,19292,22503],#[0,2048,5259,8471,11682,14032,16942,19292,21340],#[0,3211,6423,9634,11984,14894,17244,19292,22503],#[0,3211,6423,9634,11984,14894,17244,19292,22503],#[0,3211,6423,9634,11984,15196,17244,19292,22503]],(-58),78050,2^60⟩ ⟨dn6,true,#[#[0,(-931),20842,3151,16860,7190,29382,11186,172721],#[0,13709,4082,107297,16860,10162,9231,11186,10254],#[0,2041,4039,6080,8121,10162,9231,11186,13227],#[0,12311,4082,6123,8121,426234,12117,11186,13227],#[0,(-931),1110,3151,5192,7190,9231,17372,10254],#[0,2041,4082,6123,8121,10162,12117,11186,13227],#[0,2041,4082,6123,8121,10162,12117,11186,13227],#[0,2041,4082,6123,8121,10162,12117,11186,13227]],(-58),40925,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684],#[(-9684),(-7263),(-4842),(-2421),0,2421,4842,7263,9684]],(-88),0,2^60⟩ ⟨dn7,true,#[#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076],#[(-8076),(-6057),(-4038),(-2019),0,2019,4038,6057,8076]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[0,283,20481,94,10627,(-94),21163,881,154234],#[0,10276,566,94,377,4981,189,471,0],#[0,(-471),465017,94,173676,(-94),(-566),(-283),0],#[0,283,(-189),94,377,(-94),189,471,0],#[0,39176,566,94,377,660,189,471,0],#[0,283,566,94,377,(-94),189,471,0]],(-46),(-284),2^60⟩ ⟨dn8,true,#[#[0,(-2104),17525,(-3455),(-4628),(-3686),17410,(-2797),146557],#[0,13849,13619,(-628),(-4628),(-3345),(-5979),(-8083),(-9256)],#[0,(-210),(-1351),(-2524),407213,(-4838),(-5979),468039,83829],#[0,(-1141),(-1351),(-3455),(-4628),(-5769),(-5979),(-8083),(-10187)],#[0,(-2104),(-4208),(-4418),(-5559),(-6732),(-8836),(-9046),(-10187)],#[0,(-1141),(-1351),(-3455),(-4628),(-5769),(-5979),(-8083),(-10187)]],(-34),(-22478),2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[0,4423,9036,10657,14284,16385,21425,22768,252349],#[0,5799,7142,23412,57042,20083,21425,27224,28567],#[0,5799,8050,12941,14284,20083,21425,27224,28567],#[0,24862,7142,12941,14284,20083,21425,27224,28567],#[0,5799,7142,182063,248961,159584,56498,27224,28567],#[0,5799,7142,12941,14284,25457,21425,27224,28567],#[0,5799,7142,12941,14284,20083,29678,30135,28567]],(-56),99984,2^60⟩ ⟨dn9,true,#[#[0,1616,17863,5042,6462,9080,26403,11309,248815],#[0,1616,3231,19807,51175,8078,9694,11309,12925],#[0,28351,29095,4847,6462,8078,9694,11309,12925],#[0,1616,3231,31588,75794,8078,9694,11309,12925],#[0,1616,8097,151635,6462,8078,9694,11309,12925],#[0,1616,3231,4847,6462,8078,9694,11309,12925],#[0,29259,29209,4847,6462,8078,9694,11309,12925]],(-56),45235,2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-4096),(-4796),11768,(-459),10833,3877,7973,33519],#[0,(-700),(-4096),(-8192),(-4096),(-3856),24425,481,4577],#[0,4096,4337,8433,8674,12770,12069,7973,4577]],(-20),(-219),2^60⟩ ⟨dn10,true,#[#[0,(-4096),(-4964),9525,37512,9351,3114,7210,80676],#[0,3370,7466,5421,8078,11448,15544,14676,10580],#[0,4096,145810,10124,500912,12174,15544,14676,10580]],(-16),10580,2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,30535,5110,7112,9533,11954,14375,42746,544035],#[0,2345,4766,8123,9609,12030,14375,16721,19142],#[0,2345,27100,46424,62730,12030,14375,16721,23293],#[0,9980,37518,7264,9609,11954,14375,34106,19218],#[0,2345,4766,14609,39339,14142,14375,16721,56836],#[0,2421,4843,7264,9685,12030,14375,16797,19218],#[0,2345,4766,20753,47531,20286,14375,16721,42500]],(-56),66881,2^60⟩ ⟨dn11,true,#[#[0,30249,4039,6058,8078,10097,12117,39420,549223],#[0,2019,4039,6058,8078,10097,12117,14136,16156],#[0,2019,4039,6058,8078,10097,12117,14136,16156],#[0,2019,4039,6058,8078,10097,12117,14136,16156],#[0,2019,4039,11481,37420,11307,12117,14136,63168],#[0,2019,4039,6058,8078,10097,12117,14136,16156],#[0,2019,4039,17625,45612,17451,12117,14136,48832]],(-56),56543,2^60⟩
def dn12 : Donors := ⟨#[11,23],#[35,47,59,71],#[2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,4096,10760,4096,20354,5121,11076,23364,27460],#[0,95830,18243,112675,19268,115052,19268,23364,27460]],(-16),27460,2^60⟩ ⟨dn12,true,#[#[0,288113,314127,184320,297925,290205,334868,315392,327680],#[0,69632,187815,445911,229376,266240,669051,315392,327680]],(-18),331776,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,23967,4805,8850,9685,13693,14490,36178,523131],#[0,2402,4805,7207,9609,12087,15001,17077,34059],#[0,2402,22032,7283,75597,45251,68738,16892,19370],#[0,2402,4805,7283,9685,12087,14490,23702,19294],#[0,2402,4881,20867,47645,20400,14490,16892,42672],#[0,2402,4881,7283,14490,232960,14490,16892,19370]],(-48),57882,2^60⟩ ⟨dn13,true,#[#[0,23643,3925,7683,8192,11722,12117,32815,528281],#[0,2435,4267,31619,8192,39640,13543,14422,16384],#[0,1962,34855,6230,8192,10154,12459,14422,16384],#[0,42011,4267,6230,8192,10154,47730,53717,16384],#[0,1962,3925,17511,45498,17337,12117,14079,48775],#[0,2305,14593,295660,14593,10497,83620,14422,16384]],(-48),48809,2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,9825,15969,31721,58265,30786,24642,22911,83620],#[0,18227,15969,69696,31937,38081,51368,35199,29055],#[0,9825,15969,25793,31937,38081,36930,35199,29055],#[0,17120,15969,153656,31937,38081,36930,43074,29055],#[0,9825,144022,25793,31937,38081,36350,30206,29055]],(-40),90047,2^60⟩ ⟨dn14,true,#[#[0,2255,8117,21703,14527,21529,16309,14371,49067],#[0,8933,10602,37353,99905,18246,16309,17832,22719],#[0,(-1937),3925,149403,14527,154172,16309,14371,16042],#[0,20574,5974,11836,16722,18246,16309,58329,18091],#[0,(-1937),4207,8811,14527,373518,16309,14371,16042]],(-40),45051,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,22959,45589,58925,57902,66094,57902,41505,42993],#[0,8192,16516,77163,130094,77191,67517,41505,25107],#[0,35031,23500,34943,104552,66094,57902,41505,25107]],(-26),91201,2^60⟩ ⟨dn15,true,#[#[0,25105,46630,49187,45760,57995,55170,37744,36746],#[0,28486,12992,38097,45760,70414,32534,43720,15277],#[0,3107,12992,37568,45760,62720,28503,22023,15277]],(-24),61037,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,9438,22703,24834,19854,26043,33247,34568,35702],#[0,7204,16642,24834,61857,25055,65780,38447,33468],#[0,7204,16642,24834,23733,25055,33247,38447,33468]],(-22),58301,2^60⟩ ⟨dn16,true,#[#[0,8192,11293,19485,22585,30777,38969,42070,50262],#[0,8192,16384,19485,27677,30777,38969,42070,50262],#[0,8192,16384,19485,68315,30777,38969,42070,50262]],(-26),81039,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,56444,11202,10676,16929,15519,20468,68655,612952],#[0,4949,7775,14028,18977,17567,23820,23294,28243],#[0,4949,17875,14028,25471,19755,30264,23294,181195],#[0,6253,22637,14028,18977,19755,60478,31958,29547]],(-32),57790,2^60⟩ ⟨dn17,true,#[#[0,56049,9095,8586,15365,12625,17172,65220,618031],#[0,4547,6863,8586,13134,10393,17172,16664,66295],#[0,2315,33575,8586,20247,12625,42115,14432,180258],#[0,6779,23163,8586,15365,15104,49858,18896,21211]],(-32),40190,2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-6144),(-15034),(-8890),(-2746),724,33896,13960,20104],#[0,6144,13236,19380,22849,28993,35137,28993,20104]],(-16),20103,2^60⟩ ⟨dn18,true,#[#[0,(-6144),(-16510),(-22654),(-16510),(-2161),5918,12062,18206],#[0,6144,14222,28572,34716,40860,34716,28572,18206]],(-16),18205,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,24041,4650,8810,11498,13652,14449,36252,523206],#[0,5844,7793,8796,14654,15644,19291,20294,30001],#[0,1949,7793,8796,12443,14523,29791,20294,137060],#[0,1003,6847,8796,19525,14567,66908,20294,21297]],(-32),43539,2^60⟩ ⟨dn19,true,#[#[0,21791,4039,7683,8078,11722,12117,30962,526429],#[0,395,4039,4434,8078,8473,12117,12512,39797],#[0,395,4847,4434,8078,8473,21351,12512,136982],#[0,395,4039,4434,13179,8473,21389,12512,16156]],(-32),29063,2^60⟩
def bank20 : Tariff := .frozen ⟨#[19,39,59,79],(-2),0⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,36864,59424,87093,84022,94262,71738,55296,39994],#[0,21977,34870,224297,305114,213149,79945,25104,25107],#[0,21977,34870,89373,140255,84026,85870,36227,25107]],(-24),109129,2^60⟩ ⟨dn21,true,#[#[0,31245,52815,79758,74879,88565,61241,43884,36746],#[0,9776,33769,62591,288255,62591,39268,26980,15277],#[0,48022,31346,77048,125253,82624,50888,63255,15277]],(-24),90156,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,12675,22915,50021,60261,50021,31665,25914,32944],#[0,27106,37346,50021,62373,51426,119768,35435,17079],#[0,27106,37346,50021,275268,51426,45675,35435,17079]],(-24),77340,2^60⟩ ⟨dn22,true,#[#[0,10240,20198,46072,67999,45898,28390,22357,49715],#[0,24957,79048,45154,62120,49692,96512,33418,25936],#[0,15674,40999,219396,312924,49692,50161,33418,16654]],(-24),72048,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,39247,6110,4394,17529,9236,15376,51458,581419],#[0,(-2833),9481,8298,6543,12205,18345,10052,253060],#[0,(-8292),20938,3509,2690,9236,33442,10052,167867]],(-24),19288,2^60⟩ ⟨dn23,true,#[#[0,35919,4039,2340,13032,6379,12117,45091,583566],#[0,(-6131),4039,3838,3123,7702,12117,5464,257218],#[0,(-6653),15120,2340,1800,6379,23546,5464,171264]],(-24),11842,2^60⟩
def bank24 : Tariff := .one ⟨#[47,71],0,14⟩ 23
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,43763,64645,49453,63943,48985,74254,43524,155320],#[0,14490,28973,49453,82336,50465,62095,43524,28734],#[0,14323,(-467),72967,63776,48985,30414,43524,28567]],(-24),92509,2^60⟩ ⟨dn25,true,#[#[0,2288,22768,14104,29803,13930,30845,8719,129431],#[0,15269,11621,30974,63714,33579,29199,28368,16925],#[0,22357,2605,49923,99744,33579,13099,28368,12925]],(-24),42298,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,16198,53062,96663,84509,101974,61224,29023,18027],#[0,19159,67703,72221,92708,73512,135970,30315,18027],#[0,19159,87291,337157,129751,117463,196096,29023,18027]],(-24),102535,2^60⟩ ⟨dn26,true,#[#[0,14798,51662,66179,78467,70830,58542,27045,35821],#[0,14517,76463,66179,91394,70830,58542,27045,25708],#[0,8217,45081,59879,72167,344928,58542,27045,19408]],(-24),97875,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,22052,40484,53508,57659,58378,49107,33700,31393],#[0,4152,17175,39227,57659,58378,49107,30675,31393],#[0,22052,40484,53508,57659,58378,39946,30675,31393]],(-24),89052,2^60⟩ ⟨dn27,true,#[#[0,17315,35747,53061,54134,62676,71766,59112,39976],#[0,1073,18387,36819,268699,176896,22345,31434,39976],#[0,17315,35747,53061,54134,62676,71766,60020,39976]],(-24),94110,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-12288),(-43944),(-56232),14283,(-23364),(-11076),(-11332),956],#[0,12288,12032,24320,225743,140582,44900,42966,956]],(-16),956,2^60⟩ ⟨dn28,true,#[#[0,(-12288),(-29551),(-41839),(-66946),(-18195),(-17794),(-9070),3218],#[0,12288,21011,152702,227363,153143,32768,20480,3218]],(-16),3217,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,81782,1543,(-23108),(-17821),(-18266),10808,93993,695634],#[0,83185,112259,150058,140486,153965,121122,93993,408680]],(-16),122665,2^60⟩ ⟨dn29,true,#[#[0,81782,1094,(-23540),(-18990),(-19501),9171,90953,701108],#[0,81782,110454,147492,138615,151357,118532,90953,414388]],(-16),119625,2^60⟩
def bank30 : Tariff := .frozen ⟨#[29,59],(-2),0⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,61302,1543,(-25156),(-15773),(-20314),10808,73513,646482],#[0,62705,93827,125482,120006,129389,102690,73513,359528]],(-16),104233,2^60⟩ ⟨dn31,true,#[#[0,61302,1094,(-25588),(-16942),(-21549),9171,70473,651956],#[0,61302,92022,122916,118135,126781,100100,70473,365236]],(-16),101193,2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-10338),(-26722),(-15912),(-26232),(-9848),1715,(-9314),2830],#[0,12143,1114,12678,40481,18742,62839,13167,2830]],(-16),2829,2^60⟩ ⟨dn32,true,#[#[0,(-695),(-17079),(-13085),11169,(-13488),(-9494),(-3397),2017],#[0,5414,11511,15505,(-879),15102,19096,2712,2017]],(-16),2017,2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-20235),(-40715),(-102155),(-117190),(-55750),(-5993),15592,36072],#[0,21585,71342,283939,153262,284051,143298,56307,36072]],(-16),36072,2^60⟩ ⟨dn33,true,#[#[0,(-20480),(-24573),(-70330),(-67017),(-61523),(-16033),4447,43017],#[0,20480,65970,86450,91944,260922,74777,45407,24927]],(-16),24927,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-16384),(-28332),(-16411),(-21694),(-16042),(-26018),(-9634),44895],#[0,16384,44051,22792,28445,23161,35082,23134,6750]],(-16),6750,2^60⟩ ⟨dn34,true,#[#[0,(-7620),(-19627),(-3340),(-9392),(-1282),(-13781),4497,20881],#[0,18278,51747,22163,30273,24220,40508,30394,20881]],(-16),20880,2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-24576),(-20947),(-61108),(-44748),(-60133),32886,(-7485),17091],#[0,24576,52648,453607,561526,437489,232107,41667,17091]],(-16),17091,2^60⟩ ⟨dn35,true,#[#[0,(-24576),(-25462),(-66750),(-51803),(-62155),(-7883),(-12288),12288],#[0,24576,49867,441200,64091,79038,185609,36864,12288]],(-16),12288,2^60⟩
def bank36 : Tariff := .frozen ⟨#[35,71],0,0⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,36864,1123,5169,(-10162),10011,10808,49075,536028],#[0,38267,75952,89290,96102,93197,84816,49075,249075]],(-16),85939,2^60⟩ ⟨dn37,true,#[#[0,36864,979,4737,(-11332),8776,9171,46035,541502],#[0,36864,73842,86724,94231,90588,81920,46035,254782]],(-16),82899,2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-9512),(-21640),(-9121),(-27228),(-5777),(-14779),3653,22085],#[0,18432,36864,30881,49313,31206,43725,31597,22085]],(-16),22085,2^60⟩ ⟨dn38,true,#[#[0,(-15643),(-30151),(-10831),(-25613),(-2198),(-21959),(-3527),14905],#[0,18432,36864,22087,40519,26624,45056,30549,14905]],(-16),14905,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-24576),(-36635),(-61211),(-111743),(-87167),(-13439),11137,40590],#[0,24576,98304,122880,436456,122880,72348,60289,35713]],(-16),35713,2^60⟩ ⟨dn39,true,#[#[0,(-24576),(-49152),(-68698),(-55684),(-59776),7325,9,36517],#[0,24576,130178,84361,470567,93282,73737,49161,24585]],(-16),24584,2^60⟩
def bank40 : Tariff := .frozen ⟨#[39,79],2,0⟩
def chart : Sheet := ⟨frame,256,#[1296412,1460252,1530335,1682109,1573653,2066785,1583893,2047805,1948570,2232866,1621984,3307655,1633962,2259982,2607397,2607217,1599884,3279214,1633922,5918720,2600749,2345848,1598786,4154840,2149415,2487503,2695052,3281574,1517139,9036800,1535571,3148361,2607688,2229030,2824001,12025856,1627335,2383308,2783571,11829248,1296412,4443151,1296412,2987734,3578608,1916813,1296412,9446400,1583893,3249978,2055041,3149217,1296412,4470555,2222388,4142500,2129809,2044085,1296412,14712832,1296412,2039989,3556002,3176951,2249069,4697002,1296412,2897638,2056033,5161070,1296412,14123008,1296412,2102240,3700862,3109390,2249012,5104267,1296412,10265600,2695052],#[0,4074847,2427413,1595794,1350158,1608464,2461144,4138254,0,0,1874095,634775,(-1630),(-191755),2235,650929,1910613,4158863,2434473,635579,(-371856),(-837696),(-964636),(-833657),(-363664),659811,2478132,1602569,1,(-837712),(-1130524),(-1213468),(-1130524),(-829635),11595,1661042,1358555,(-190585),(-964636),(-1213468),(-1296412),(-1213468),(-964636),(-181414),1410758,1613228,4376,(-832870),(-1130524),(-1213468),(-1130524),(-824792),15970,1671702,2506737,654872,(-362057),(-828429),(-964168),(-824390),(-353979),679106,0,4159453,1920238,663678,12659,(-179543),16524,679948,1956760,0,0,4166179,2495047,1650346,1404115,1663017,2528782,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[2,3,4,6,12],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349150207,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def allowedList : Array (List Cell) := #[[22,30,31,32,38,39,40,41,42,48,49,50],[38,42,58],[21],[20,24],[29,33,47,51,57,59],[12,14,19,20,24,28,34,44,46,52,56,60,66,67,68,76],[29,33,47,51,57,59],[11,12,14,19,20,24,28,34,43,44,46,52,56,60,66,68,76],[12,14,20,24,28,37,43,44,46,56,60,66,67,68,76],[11,15,19,34,44,52,55,66,67,68,76],[13,21,23,29,33,37,43,44,47,51,57,59,67,76],[2,6,10,16,26,35,44,53,61,64,70,75,76,77],[13,20,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[11,15,19,25,34,43,44,52,55,61,65,66,68,69,76],[11,15,19,25,27,36,44,45,55,61,65,69,75,76,77],[3,4,5,11,15,19,25,27,44,45,55,61,65,69,76],[13,21,23,29,33,37,43,44,47,51,57,59,67,76],[2,6,10,16,18,26,27,36,45,54,64,70,74,75,76,77,78],[13,20,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[62],[3,4,5,11,15,19,25,27,36,44,45,55,61,65,69,76],[4,11,15,19,25,34,44,52,55,61,65,66,68,69,76],[13,21,23,29,33,37,43,44,47,51,57,59,67,76],[1,2,6,10,16,25,26,27,36,45,54,63,75,76,77],[11,12,14,15,19,34,43,44,52,55,66,67,68,76],[3,4,5,11,15,19,25,27,36,44,45,55,61,65,69,76],[3,5,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77],[2,6,10,16,26,27,35,44,45,53,54,64,70,74,75,76,77,78],[13,21,23,29,33,37,42,43,44,47,51,57,58,59,67,76],[71],[13,21,23,29,33,37,42,43,44,47,51,57,58,59,67,76],[2,3,5,6,10,16,26,27,35,44,45,53,54,64,70,75,76,77],[3,4,5,10,16,25,27,35,44,45,53,61,64,65,69,70,76],[11,15,19,25,34,44,52,55,61,66,68,76],[2,6,10,16,26,27,36,45,54,64,70,75,76,77],[72],[13,20,24,29,33,37,43,44,47,51,56,57,59,60,67,76],[3,4,5,11,15,19,25,27,44,45,55,61,65,69,76],[2,3,5,6,10,16,26,27,36,44,45,61,64,70,75,76,77],[80],[22,30,31,32,38,39,40,41,42,48,49,50],[1,7,17,26,27,44,45,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50],[2,3,5,6,10,26,27,35,44,45,53,61,64,75,76,77],[2,6,10,16,18,26,27,36,45,54,64,70,74,75,76,77,78],[12,14,20,24,28,34,43,44,46,52,56,60,66,67,68,76],[22,30,31,32,38,39,40,41,42,48,49,50],[79],[29,33,47,51,57,59],[2,3,5,6,10,16,18,26,27,36,45,54,64,70,75,76,77],[11,12,14,20,24,28,34,43,44,46,52,56,60,66,67,68,76],[2,6,10,16,26,27,35,44,45,53,54,64,70,75,76,77],[22,30,31,32,38,39,40,41,42,48,49,50],[7,17,26,35,44,53,54,63,73,74,75,76,77,78],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[1,2,6,7,16,18,26,27,36,45,54,63,70,74,75,76,77,78],[11,12,14,15,19,28,34,44,46,52,55,66,68,76],[12,13,14,20,24,28,37,43,44,46,56,60,67,76],[22,30,31,32,38,39,40,41,42,48,49,50],[0],[22,30,31,32,38,39,40,41,42,48,49,50],[12,13,14,20,24,28,37,43,44,46,56,60,67,76],[2,6,10,16,18,26,27,36,45,54,64,70,74,75,76,77,78],[2,3,5,6,10,16,26,27,35,44,45,53,54,64,70,75,76,77],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[1,7,17,26,35,44,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50],[2,3,5,10,16,26,27,35,44,45,53,61,64,69,70,75,76,77],[12,14,19,20,24,28,34,44,46,52,56,60,66,68,76],[1,7,17,26,35,44,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50],[8],[22,30,31,32,38,39,40,41,42,48,49,50],[12,13,14,20,24,28,37,43,44,46,56,60,67,76],[2,6,10,16,18,26,27,36,45,54,64,70,74,75,76,77,78],[2,6,10,16,26,27,36,45,54,64,70,75,76,77],[11,15,19,25,34,43,44,52,55,61,65,66,67,68,69,76],[7,17,26,35,44,53,54,63,73,74,75,76,77,78],[22,30,31,32,38,39,40,41,42,48,49,50],[9],[3,5,11,15,19,25,27,36,44,45,55,61,65,69,75,76,77]]
def places(i:Cell):List Cell := allowedList[i.val]?.getD []
def occupied(i:Cell):Finset Cell := (places i).toFinset
def x0(s:Cell):ℤ := ((s.val/9:ℕ):ℤ)-4
def y0(s:Cell):ℤ := ((s.val%9:ℕ):ℤ)-4
theorem coordinates(s:Cell):x s=2*x0 s ∧ y s=2*y0 s:=by constructor <;> simp only [x,y,x0,y0] <;> ring

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain0: ∀k:Fin 9,∀s:Cell,chart.allows (tile 0 k) s=true → chart.row (tile 0 k)+chart.col s-chart.salary (tile 0 k) s ≤ 374 → s∈places (tile 0 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain1: ∀k:Fin 9,∀s:Cell,chart.allows (tile 1 k) s=true → chart.row (tile 1 k)+chart.col s-chart.salary (tile 1 k) s ≤ 374 → s∈places (tile 1 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain2: ∀k:Fin 9,∀s:Cell,chart.allows (tile 2 k) s=true → chart.row (tile 2 k)+chart.col s-chart.salary (tile 2 k) s ≤ 374 → s∈places (tile 2 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain3: ∀k:Fin 9,∀s:Cell,chart.allows (tile 3 k) s=true → chart.row (tile 3 k)+chart.col s-chart.salary (tile 3 k) s ≤ 374 → s∈places (tile 3 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain4: ∀k:Fin 9,∀s:Cell,chart.allows (tile 4 k) s=true → chart.row (tile 4 k)+chart.col s-chart.salary (tile 4 k) s ≤ 374 → s∈places (tile 4 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain5: ∀k:Fin 9,∀s:Cell,chart.allows (tile 5 k) s=true → chart.row (tile 5 k)+chart.col s-chart.salary (tile 5 k) s ≤ 374 → s∈places (tile 5 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain6: ∀k:Fin 9,∀s:Cell,chart.allows (tile 6 k) s=true → chart.row (tile 6 k)+chart.col s-chart.salary (tile 6 k) s ≤ 374 → s∈places (tile 6 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain7: ∀k:Fin 9,∀s:Cell,chart.allows (tile 7 k) s=true → chart.row (tile 7 k)+chart.col s-chart.salary (tile 7 k) s ≤ 374 → s∈places (tile 7 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem nativeDomain8: ∀k:Fin 9,∀s:Cell,chart.allows (tile 8 k) s=true → chart.row (tile 8 k)+chart.col s-chart.salary (tile 8 k) s ≤ 374 → s∈places (tile 8 k):=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=306037110 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu0 : ∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true) := by decide +kernel
theorem row0 : paidOwnerPage chart freeChairs 0=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu1 : ∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true) := by decide +kernel
theorem row1 : paidOwnerPage chart freeChairs 1=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu2 : ∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true) := by decide +kernel
theorem row2 : paidOwnerPage chart freeChairs 2=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu3 : ∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true) := by decide +kernel
theorem row3 : paidOwnerPage chart freeChairs 3=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu4 : ∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true) := by decide +kernel
theorem row4 : paidOwnerPage chart freeChairs 4=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu5 : ∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true) := by decide +kernel
theorem row5 : paidOwnerPage chart freeChairs 5=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu6 : ∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true) := by decide +kernel
theorem row6 : paidOwnerPage chart freeChairs 6=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu7 : ∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true) := by decide +kernel
theorem row7 : paidOwnerPage chart freeChairs 7=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
theorem menu8 : ∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true) := by decide +kernel
theorem row8 : paidOwnerPage chart freeChairs 8=true := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
private theorem pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
private theorem pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 196560 0 122 121 (by decide +kernel)
private theorem pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ (-567840) (-73080) 85 85 (by decide +kernel)
private theorem pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1720320 1720320 48 48 (by decide +kernel)
theorem band0 : paidDivisorPage chart freeChairs 0=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
open Finset PublicNineGrid
private theorem pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 2033640 1695960 42 40 (by decide +kernel)
private theorem pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := by decide +kernel
private theorem pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 2033640 1695960 44 44 (by decide +kernel)
private theorem pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := by decide +kernel
theorem band1 : paidDivisorPage chart freeChairs 1=true := by
 apply List.all_eq_true.mpr
 intro k _
 fin_cases k
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour

namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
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
theorem genuinePhysicalCeiling(q:Board)(h20:q 19=62)(h30:q 29=71)(h36:q 35=72)(h40:q 39=80)(h48:q 47=79)(h60:q 59=0)(h72:q 71=8)(h80:q 79=9)(admissible:q 23 ∉ ({18}:Finset Cell)): DelacorteNinePhysical.physical q≤298864:=by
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
 have cap:=PublicNineGrid.originalBound chart freeChairs 298864 allBills chairs menus (by decide) (by rw [total]; decide) q he (fun i=>by
   have all:∀u v:Cell,(u=23 → v ∉ ({18}:Finset Cell)) → chart.extra u v=true := by decide +kernel
   apply all
   intro h
   subst i
   exact admissible)
 have same:=DelacorteNinePhysical.scorePaysTheRealSalary q
 omega

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem improvingBoardsUseOnlyThe1035GenuineEdges(q:Board)(pins:chart.frame.holds q)(extra:∀i,chart.extra i (q i)=true)(high:298864≤DelacorteNinePhysical.physical q): ∀i,q i∈occupied i:=by
 have allow:=fun i=>chart.permitted q pins extra i
 have physical:=DelacorteNinePhysical.scorePaysTheRealSalary q
 have sc:chart.scale=256:=rfl
 have row(j k:Fin 9):∀s:Cell,chart.allows (tile j k) s=true → chart.row (tile j k)+chart.col s-chart.salary (tile j k) s ≤ 374 → s∈places (tile j k):=by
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
 have bound:chart.row i+chart.col (q i)-chart.salary i (q i) ≤ 374:=by omega
 let j:Fin 9:=⟨i.val/9,by omega⟩
 let k:Fin 9:=⟨i.val%9,Nat.mod_lt _ (by decide)⟩
 have e:tile j k=i:=Fin.ext (by dsimp [j,k,tile];omega)
 have hz:=row j k
 rw [e] at hz
 exact List.mem_toFinset.mpr (hz (q i) (allow i) bound)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def donors : List Cell := [22,45,68]
def pinnedDonors : List Cell := []
def extraRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-512000),0,(-48256),0,0,0,0,0,(-48258),0,0,0,(-48256),0,0,0,(-48257),0,0,0,0,0,(-48256),(-48257),0,0,(-48258),0,0,0,(-48256),0,0,0,0,0,(-48257),0,(-48256),0,0,0,0,0,0,0,(-48257),0,0,0,0,0,0,0,0,(-48259),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4707),0,0,0,0,0,(-4707),0,0,0,(-4821),0,0,0,(-4707),0,0,0,0,0,(-4706),0,0,0,0,0,0,0,0,(-4706),(-4708),0,(-4707),0,0,0,0,0,(-4707),0,0,0,(-4706),0,0,0,(-4706),0,0,0,0,0,(-4706),(-4707),(-4707),0,0,0,0,0,0,0,(-4708),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-172),0,0,0,0,(-175),(-173),0,0,0,(-287),0,0,0,(-173),0,0,0,0,0,(-172),0,0,0,0,0,0,0,0,0,(-173),0,(-173),0,0,0,0,0,(-173),0,0,0,(-172),0,0,0,(-172),0,0,0,0,0,(-173),0,(-173),0,0,0,0,0,0,0,(-174),0,0,0,0]]
def feesRows: Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,(-52279),0,0,0,0,0,0,0,(-520450),0,(-60745),0,0,0,0,0,(-56691),0,0,0,(-64767),0,0,0,(-101705),0,0,0,0,0,(-110876),(-649352),0,0,(-61533),0,0,0,(-69609),0,0,0,0,0,(-65973),0,(-70011),0,0,0,0,0,0,0,(-112747),0,0,0,0,0,0,0,0,(-642710),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,(-1005),0,(-9576),0,0,0,0,0,(-18227),0,0,0,(-26419),0,0,0,(-6874),0,0,0,0,0,(-18468),0,0,0,0,0,0,0,0,(-16713),(-268469),0,(-10781),0,0,0,0,0,(-22376),0,0,0,(-27090),0,0,0,(-35168),0,0,0,0,0,(-18596),(-17882),(-22461),0,0,0,0,0,0,0,(-260891),0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,5952,0,1741,0,0,0,0,(-14460),(-36231),0,0,0,(-44771),0,0,0,2971,0,0,0,0,0,(-9145),0,0,0,0,0,0,0,0,0,(-174127),0,(-2756),0,0,0,0,0,(-14873),0,0,0,(-48734),0,0,0,(-57160),0,0,0,0,0,(-12565),0,(-16604),0,0,0,0,0,0,0,(-169841),0,0,0,0]]
def slot(i:Cell):ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3][i.val]?.getD 3
def extra(i s:Cell):ℤ := ((extraRows[slot i]?.getD #[])[s.val]?).getD 0
def fees(i s:Cell):ℤ := ((feesRows[slot i]?.getD #[])[s.val]?).getD 0

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def globalFees(d:ℕ)(i s:Cell):ℤ := match d with
 | 23 => D23.extra i s
 | _ => 0
def globalDividend(d:ℕ):ℤ := match d with
 | 23 => 68809
 | _ => 0
def rowValues : Array ℤ := #[0,163840,(-229822),385695,277239,770372,287479,751392,652157,936452,325571,2011241,337550,963568,1310984,1310804,303471,1982801,337509,5918720,1304336,1049435,350629,2858426,853002,1191089,1398638,1985161,220726,9036800,239158,1851948,1311275,932616,1527590,12025856,330922,1086894,1487158,11829248,0,3146739,0,1691320,2282196,625106,0,9446400,287479,1953566,758627,1852803,0,3174143,925974,2846088,833395,747672,0,14712832,0,743576,2259589,1880538,952655,3400590,0,1601223,759792,3864660,0,14123008,0,805826,2404450,1812976,952598,3807856,0,10265600,1398638]
def seatValues : Array ℤ := #[0,5371257,3723824,2892206,2646571,2904877,3757557,5434665,0,0,3170506,1931189,1294783,1104658,1298648,1947343,3207026,5455275,3730885,1931993,924557,922461,331776,462756,932749,1956225,3774545,2898980,1296414,458702,165888,82944,165888,466778,1308008,2957455,2654966,1105828,331776,82944,0,82944,331776,1114999,2707171,2909639,1300789,463544,165888,82944,165888,471620,1312384,2968115,3803149,1951286,934356,467984,332244,472022,942434,1975519,0,5455865,3216652,1960091,1309072,1116870,1312937,1976361,3253174,0,0,5462591,3791459,2946759,2700529,2959431,3825194,0,0]
def ro(i:Cell):ℤ:=rowValues[i.val]?.getD 0
def co(s:Cell):ℤ:=seatValues[s.val]?.getD 0
theorem jointPhysicalTotal : (∑i,ro i)+(∑s,co s)-(∑d∈Icc 1 40,chart.low d)-(∑d∈Icc 1 40,globalDividend d)=306021412:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
def band0 : Stripe := ⟨⟨0,0,1,1,#[]⟩,#[0xe8d4a51000]⟩
def band1 : Stripe := ⟨⟨(-3),(-3),8,8,#[]⟩,#[0x5f5e10000005f5e10000005f5e10000005f5e1000e8d4a443c900005f5e10000005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e1000e8d4a422b700005f5e1000e8d49d1efe00005f5e10000005f5e100,0x5f5e10000005f5e1000e8d4a4130100005f5e10000005f5e10000005f5e1000e8d4a4328d00005f5e100,0xe8d49b27780e8d4a35ee400005f5e10000005f5e10000005f5e10000005f5e10000005f5e1000e8d4a382b7,0x5f5e10000005f5e1000e8d4a4001700005f5e10000005f5e10000005f5e1000e8d4a41fa300005f5e100,0x5f5e10000005f5e10000005f5e1000e8d4a3fe8500005f5e1000e8d4a40e4b00005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e10000005f5e1000e8d4a3579500005f5e10000005f5e10000005f5e100,0x5f5e10000005f5e10000005f5e10000005f5e1000e8d49b416a00005f5e10000005f5e10000005f5e100]⟩
def band2 : Stripe := ⟨⟨(-6),(-6),15,15,#[]⟩,#[0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a41e610000bebc2000e8d4a43fdc0000bebc2000000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a3fd4f0000bebc2000e8d4a41eca0000bebc2000e8d4a3fc960000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d4a3fba50000bebc2000e8d4a40f140000bebc2000e8d4a40d250000bebc2000e8d4a42ea00000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000e8d49b02100e8d4a3da930e8d4a402800e8d4a35af70000bebc2000e8d4a3cbce0000bebc2000e8d4a407dd0000bebc2000e8d4a3eb5a0000bebc2000000bebc200,0xbebc2000000bebc2000e8d49ac0450e8d4a3cadd0e8d4a3e16e0e8d4a3ec610e8d49cddb50e8d4a3fc2a0000bebc2000e8d4a3fa3b0000bebc2000e8d4a41bb60000bebc2000e8d4a417b30000bebc200,0xbebc2000e8d49adf540e8d4a316c00e8d4a3d1b80e8d4a3cb4f0000bebc2000e8d4a3d91d0e8d4a3f1440e8d4a3fa980000bebc2000e8d4a40a5e0000bebc2000e8d4a3d8700000bebc2000e8d4a367dd,0xe8d4970ec30e8d49f462f0e8d4a31d9b0e8d4a3bb990000bebc2000e8d4a399570000bebc2000e8d4a3ec0c0e8d4a3fdef0e8d4a3fb250000bebc2000e8d4a3c7180000bebc2000e8d4a408700000bebc200,0xbebc2000e8d49ad0100e8d4a3077c0e8d4a3bece0e8d4a3b6610000bebc2000e8d4a3cafa0e8d4a3de5a0e8d4a3da130e8d49cd9240e8d4a3e3ab0000bebc2000e8d4a3f3710000bebc2000e8d4a3589a,0xbebc2000000bebc2000e8d49a9e180e8d4a3a8af0e8d4a3bd3c0e8d4a3bb440e8d4a3cd270e8d4a3ca5d0000bebc2000e8d4a3dad00e8d4a3ecb30e8d4a3e9e90000bebc2000e8d4a3f5860000bebc200,0xbebc2000000bebc2000000bebc2000e8d49acfbb0e8d4a3a71d0e8d4a3190a0e8d4a3b6e30000bebc2000e8d4a396450000bebc2000e8d4a3d4680e8d4a33cdd0e8d4a3e42e0000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000e8d4972c5d0e8d4a3a85a0e8d4a3ba3d0e8d4a3b7730000bebc2000e8d4a3c7e60e8d4a3d9c90e8d4a3d6ff0000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49aea020e8d4a3a6c80e8d4a3b8ab0e8d4a3b68e0e8d4a3c8710e8d4a3c5a70e8d49b174d0000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49ab80a0e8d4a2ffd80e8d4a311bb0e8d4a30ef10e8d49ad7980000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d49ae9ad0e8d49f5c7a0e8d49af8c60000bebc2000000bebc2000000bebc2000000bebc2000000bebc200,0xbebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000e8d497464f0000bebc2000000bebc2000000bebc2000000bebc2000000bebc2000000bebc200]⟩
def band3 : Stripe := ⟨⟨(-9),(-9),22,22,#[]⟩,#[0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a4252e00011e1a3000e8d4a446a900011e1a3000e8d4a4571c00011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a4041c00011e1a3000e8d4a4259700011e1a3000e8d4a4360a0e8d4a3e5e50e8d4a413d60e8d4a4076000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d4a4027200011e1a3000e8d4a41c2300011e1a3000e8d4a426540e8d4a3c4d30e8d4a4356d0e8d4a3e64e0e8d4a44b770e8d4a3c41a00011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49b08dd0e8d4a3e1600e8d4a4094d0e8d4a3fb110e8d4a419c00e8d4a3d8dd0e8d4a3c3290e8d4a40eaa0e8d4a3d6980e8d4a42a650e8d4a3d4a90e8d4a408310e8d4a3f62400011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49ac7120e8d4a3d7ec0e8d4a3e83b0e8d4a3f32e0e8d4a3f8ae0e8d4a405c30e8d4a3a2170e8d4a4136a0e8d4a3227b0e8d4a422830e8d4a393520e8d4a435180e8d4a3cf610e8d4a43a3b0e8d4a3b2de00011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a3000e8d49ae6210e8d4a3b6da0e8d4a3dec70e8d4a3d21c0e8d4a3e8f80e8d4a3e4b10e8d4a3f8110e8d4a401650e8d4a40e1b0e8d4a411d80e8d4a3c3ae0e8d4a4219e0e8d4a3c1bf0e8d4a413780e8d4a3e33a0e8d4a3f6f50e8d4a3df3700011e1a300,0x11e1a30000011e1a30000011e1a3000e8d49a9c8c0e8d4a3a7240e8d4a3bdb50e8d4a3c8a80e8d4a334db0e8d4a3d8710e8d4a344310e8d4a3f2d90e8d4a404bc0e8d4a4034c0e8d4a4152f0e8d4a412650e8d4a3c21c0e8d4a40f3d0e8d4a3d1e20e8d4a427510e8d4a39ff40e8d4a4234e0e8d4a32f61,0x11e1a30000011e1a3000e8d49abb9b0e8d4a2f3070e8d4a3adff0e8d4a3a7960e8d4a3c8670e8d4a3bd2e0e8d4a3d60e0e8d4a3d6df0e8d4a3e5270e8d4a3e6a50e8d4a3f7bc0e8d4a3f1530e8d4a3fcdf0e8d4a406330e8d4a3c2a90e8d4a415f90e8d4a38e9c0e8d4a3e40b0e8d4a3cff40e8d4a37378,0x11e1a3000e8d49837250e8d4a06e910e8d4a2f9e20e8d4a397e00e8d4a3a7550e8d4a3b2480e8d4a3c4090e8d4a3c8530e8d4a3da360e8d4a3d76c0e8d4a3e4670e8d4a3e19d0e8d4a3f3800e8d4a3f7a70e8d4a4098a0e8d4a406c00e8d4a3ab2f0e8d4a410f20e8d4a3baf50e8d4a4140b0e8d4a3201e,0xe8d49466940e8d49c9e000e8d4a0756c0e8d4a2e3c30e8d4a39b150e8d4a392a80e8d4a30e590e8d4a3adea0e8d4a3c1a40e8d4a3c07f0e8d4a3d16b0e8d4a3d0450e8d4a382c80e8d4a3db350e8d4a3e9f50e8d4a3efd40e8d4a3a2540e8d4a3ff9a0e8d4a3b16d0e8d4a3ff0c0e8d4a3bd0a0e8d4a36435,0x11e1a3000e8d49827e10e8d4a05f4d0e8d4a2e3820e8d4a384f60e8d4a399830e8d4a3978b0e8d4a3a96e0e8d4a3b1f30e8d4a3c3d60e8d4a3c10c0e8d4a3d17d0e8d4a3ceb30e8d4a3e0960e8d4a3e1480e8d4a3f32b0e8d4a3f0610e8d4a3f84e0e8d4a3f5840e8d4a3abb20e8d4a4012100011e1a300,0x11e1a30000011e1a3000e8d49a95f70e8d4a2cd630e8d4a384b50e8d4a383640e8d4a390dc0e8d4a3932a0e8d4a3a4410e8d4a3ad950e8d4a3bf780e8d4a3be080e8d4a3cfeb0e8d4a3cdce0e8d4a3dfb10e8d4a3dce70e8d4a38f6a0e8d4a3e0030e8d4a39e830e8d4a3efc900011e1a3000e8d4a34dd6,0x11e1a30000011e1a30000011e1a3000e8d49a63ff0e8d4a36e960e8d4a383230e8d4a384a10e8d4a396840e8d4a393ba0e8d4a309c80e8d4a3ab300e8d4a3bd130e8d4a3baf70e8d4a3ccda0e8d4a3ca100e8d4a37e120e8d4a3d3810e8d4a3e5640e8d4a3e29a00011e1a3000e8d4a3eac200011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a3000e8d49a95a20e8d4a36d040e8d4a37df20e8d4a3830f0e8d4a394f20e8d4a392d50e8d4a3a4b80e8d4a3a1ee0e8d4a3ad450e8d4a3b2630e8d4a3c4460e8d4a3c2290e8d4a3d40c0e8d4a3d1420e8d4a332190e8d4a3d96a00011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49a5d3c0e8d4a36e410e8d4a380240e8d4a37d5a0e8d4a38c4b0e8d4a38dcd0e8d4a39fb00e8d4a39d960e8d4a3af790e8d4a3acaf0e8d4a3bb9e0e8d4a3bd220e8d4a3cf050e8d4a3cc3b00011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49aafe90e8d4a36caf0e8d4a37e920e8d4a37c750e8d4a38e580e8d4a38b8e0e8d4a2fbdf0e8d4a39c040e8d4a3ade70e8d4a3abca0e8d4a3bdad0e8d4a3bae30e8d49b0c8900011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49a7df10e8d4a3677e0e8d4a379610e8d4a377450e8d4a389280e8d4a3870a0e8d4a398ed0e8d4a396d10e8d4a3a8b40e8d4a3a5ea0e8d49accd400011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49aaf940e8d4a365ec0e8d4a377cf0e8d4a375b30e8d4a387960e8d4a385790e8d4a3975c0e8d4a394920e8d49aee0200011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49a772e0e8d4a2befc0e8d4a2d0df0e8d4a2cec30e8d4a2e0a60e8d4a2dddc0e8d49aa68300011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d49aa8d10e8d4a068670e8d4a07a4a0e8d4a077800e8d49ac7b100011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d498523c0e8d49cc5090e8d498615500011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300,0x11e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a3000e8d494aede00011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a30000011e1a300]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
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
theorem terminalSalary : ∀p∈band3.book.loc,99939+band3.book.cap p ≤ 22528*(p.1^2+p.2^2):=by
 intro p h
 obtain ⟨j,k,rfl⟩:=band3.box.represent h
 have all:∀j:Fin 22,∀k:Fin 22,99939+band3.rent (band3.box.pos j k) ≤ 22528*((band3.box.pos j k).1^2+(band3.box.pos j k).2^2):=by decide +kernel
 exact all j k
theorem actualDonorLocations(q:Cell→Cell)(held:∀i∈donors,q i∈occupied i): 99939+(donors.map (fun i=>fees i (q i))).sum ≤ 22528*((0+(donors.map (fun i=>x0 (q i))).sum)^2+(0+(donors.map (fun i=>y0 (q i))).sum)^2):=by
 have path:PrefixChain x0 y0 fees occupied donors band0.book band3.book:=
  PrefixChain.cons edge0 (PrefixChain.cons edge1 (PrefixChain.cons edge2 (PrefixChain.nil band3.book)))
 apply genuineTwoDimensionalDividend path q held (0,0) _ 99939 22528 terminalSalary
 constructor
 · exact band0.box.memOfWithin (by decide +kernel)
 · decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem trueBankFromThisDonor(q:Board)(held:chart.frame.holds q)(restrict:∀i,q i∈occupied i):chart.low 23+68809+(∑i,extra i (q i)) ≤ bank chart.scale chart.pay q 23:=by
 have shape:labels 23=(pinnedDonors++donors).toFinset:=by decide +kernel
 have distinct:(pinnedDonors++donors).Nodup:=by decide +kernel
 have pins:∀i∈pinnedDonors,i∈chart.frame.pinned:=by decide +kernel
 have sx:=trueFixedAndFreeAxis q chart.frame held 23 x x0 (fun s=>(coordinates s).1) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have sy:=trueFixedAndFreeAxis q chart.frame held 23 y y0 (fun s=>(coordinates s).2) pinnedDonors donors shape distinct pins 0 (by decide +kernel)
 have charge:∀i:Cell,∀s∈places i,extra i s-chart.pay 23 i s=(if i∈donors then fees i s else 0):=by decide +kernel
 have inside(i:Cell)(hi:i∈donors):extra i (q i)-chart.pay 23 i (q i)=fees i (q i):=by simpa only [if_pos hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have outside(i:Cell)(hi:i∉donors):extra i (q i)-chart.pay 23 i (q i)=0:=by simpa only [if_neg hi] using charge i (q i) (List.mem_toFinset.mp (restrict i))
 have inc:=trueSparseWageList q donors (by decide +kernel) extra (chart.pay 23) fees inside outside
 apply trueOriginalBankFromJointTwoAxis 23 chart.scale (chart.low 23) 68809 22528 0 0 q chart.pay extra fees donors x0 y0 sx sy inc (by decide +kernel)
 have k:chart.low 23+68809=99939:=by decide +kernel
 rw [k]
 exact actualDonorLocations q (fun i _=>restrict i)

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.D23
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner0: ∀k:Fin 9,(places (tile 0 k)).all (fun s=>decide (chart.salary (tile 0 k) s ≤ ro (tile 0 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 0 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner1: ∀k:Fin 9,(places (tile 1 k)).all (fun s=>decide (chart.salary (tile 1 k) s ≤ ro (tile 1 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 1 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner2: ∀k:Fin 9,(places (tile 2 k)).all (fun s=>decide (chart.salary (tile 2 k) s ≤ ro (tile 2 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 2 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner3: ∀k:Fin 9,(places (tile 3 k)).all (fun s=>decide (chart.salary (tile 3 k) s ≤ ro (tile 3 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 3 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner4: ∀k:Fin 9,(places (tile 4 k)).all (fun s=>decide (chart.salary (tile 4 k) s ≤ ro (tile 4 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 4 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner5: ∀k:Fin 9,(places (tile 5 k)).all (fun s=>decide (chart.salary (tile 5 k) s ≤ ro (tile 5 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 5 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner6: ∀k:Fin 9,(places (tile 6 k)).all (fun s=>decide (chart.salary (tile 6 k) s ≤ ro (tile 6 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 6 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner7: ∀k:Fin 9,(places (tile 7 k)).all (fun s=>decide (chart.salary (tile 7 k) s ≤ ro (tile 7 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 7 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem jointOriginalOwner8: ∀k:Fin 9,(places (tile 8 k)).all (fun s=>decide (chart.salary (tile 8 k) s ≤ ro (tile 8 k)+co s+(∑d∈Icc 1 40,globalFees d (tile 8 k) s)))=true:=by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
open Finset PublicNineGrid ElevenPhysicalPinsNearBoard.RealNineGridDual.TwoPhysicalCoordinates
theorem noRecordPossibleOnTheActualMissing24Domain(q:Board)(held:chart.frame.holds q)(extra:∀i,chart.extra i (q i)=true):DelacorteNinePhysical.physical q≤298863:=by
 by_contra! contra
 have hi:298864≤DelacorteNinePhysical.physical q:=by omega
 have within:=improvingBoardsUseOnlyThe1035GenuineEdges q held extra hi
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

theorem missing24Bound(q:Board)(a:q 19=62)(b:q 29=71)(c:q 35=72)(d:q 39=80)(e:q 47=79)(f:q 59=0)(g:q 71=8)(h:q 79=9)(miss:q 23 ∉ ({18}:Finset Cell)):DelacorteNinePhysical.physical q ≤ 298863 := by
 have fr : chart.frame.holds q := by
  intro i hi
  change i∈({19,29,35,39,47,59,71,79}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
 apply noRecordPossibleOnTheActualMissing24Domain q fr
 intro i
 have all:∀u v:Cell,(u=23 → v ∉ ({18}:Finset Cell)) → chart.extra u v=true:=by decide +kernel
 apply all
 rintro rfl
 exact miss
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired
end
section
namespace TwoActualPrintedOwnerExclusionsAtThePerpendicularRecord
def target:Prop:=
  let I := Fin (9*9)
  let S := Fin 9 × Fin 9
  let score (q : I ≃ S) := OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val + 1)
  ∀ q : I ≃ S, q 59 = (0,0) → q 71 = (0,8) → q 79 = (1,0) →
    let w := q.trans finProdFinEquiv
    w 35=72 → w 29=71 → w 39=80 → w 47=79 → 298864 ≤ score q →
    w 19=62 ∧ w 23=18

theorem proved : target := by
 intro q a0 b0 c0
 let w:=q.trans finProdFinEquiv
 change w 35=72 → w 29=71 → w 39=80 → w 47=79 → 298864≤OMA.S_oeis_a261177.val 9 (fun p=>(q.symm p).val+1) → w 19=62 ∧ w 23=18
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
  have bound:=ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.MissingPrintedTile20InRegisteredPerpendicularRoom3.genuinePhysicalCeiling w t d f v a b c inad
  omega
 refine ⟨e,?_⟩
 by_contra miss
 have inad:w 23 ∉ ({18}:Finset (Fin 81)):=by simpa only [Finset.mem_singleton] using miss
 have bound:=ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.DirectRoom3OriginalTwentyAt62MissingRequiredTwentyFour.Paired.missing24Bound w e t d f v a b c inad
 omega
end TwoActualPrintedOwnerExclusionsAtThePerpendicularRecord
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1.H3 := TwoActualPrintedOwnerExclusionsAtThePerpendicularRecord.proved
