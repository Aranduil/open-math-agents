import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/082737af1e9b77146560f4c8dc2dd0bb844408b8/proofs/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H3.R1.H4.R1.H2.R1.H2.lean
/- Credit: @damred with OpenAI. Original 9 × 9 Delacorte board and unrestricted unmarked labels; one registered far corner geometry obligation. -/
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
  simp [Finset.sum_range_succ,pairLabels]; ring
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
def Tariff.floor (t:Tariff) (_d:ℕ) (rate:ℤ) : ℤ := match t with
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
theorem actualAssignmentAndAllPhysicalDonorCharges (c:Sheet)(_m:ℕ)(p q:Board)(v:Cell→ℤ)(i:Cell)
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
theorem atNine (f:Fin 9→ℤ)(k:Fin 9):(nine f)[k.val]?.getD 0=f k:=by simp [nine,k.isLt]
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
 simp [matrix,cell,b.isLt,atNine]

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
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(_pos:0<d)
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
def exactPairAtMinimum(t:Tariff)(f:Frame)(_m d:ℕ)(r a b:ℤ)(k l:ℕ):Bool:=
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
 simp [physicalDonorsFromLists,Donors.slot,i.isLt]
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
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners
open Finset SharedBank
def genuineRoster(c:Sheet)(i:Cell):List ℕ := (c.menu[i.val]?.getD #[]).toList
def actualTable(c:Sheet)(i:Cell):PhysicalRows :=
 let ls:=charges c i (genuineRoster c i)
 let mass:=c.scale*fastMass i
 ⟨nine (fun k=>mass*signedIndex k^2 + (ls.map (axisValue false k)).sum),
  nine (fun k=>mass*signedIndex k^2 + (ls.map (axisValue true k)).sum),ls.filterMap cashOnly⟩
theorem actualSalary(c:Sheet)(i s:Cell)(h:(genuineRoster c i).Nodup) :
 c.salary i s = atSeat (actualTable c i) s := by
 have ex:signedIndex (coordinate false s)=x s:=(signedIsCoordinate false s).symm
 have ey:signedIndex (coordinate true s)=y s:=(signedIsCoordinate true s).symm
 unfold Sheet.salary
 change _ + ∑ d ∈ (genuineRoster c i).toFinset, c.pay d i s = _
 rw [←trueCharges c i s _ h,splitAll]
 simp only [atSeat,actualTable,atNine,ex,ey]
 ring
def tablePays(c:Sheet)(m:ℕ)(i:Cell)(table:PhysicalRows):Bool:=
 (List.finRange 81).all fun s=>if c.quickAllow m i s then decide (atSeat table s≤c.row i+c.col s) else true
theorem actualTablePays(c:Sheet)(m:ℕ)(i:Cell)(t:PhysicalRows)
 (h:(genuineRoster c i).Nodup)(same:actualTable c i=t)(ok:tablePays c m i t=true):
 c.simpleRow m i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have v:=List.all_eq_true.mp ok s hs
 simpa only [actualSalary c i s h,same] using v
def paidSmallPage(c:Sheet)(m:ℕ)(j:Fin 9):Bool:=
 (List.finRange 9).all fun k=>tablePays c m (tile j k) (actualTable c (tile j k))
theorem smallPageCorrect(c:Sheet)(m:ℕ)(j:Fin 9)(nr:∀k:Fin 9,(genuineRoster c (tile j k)).Nodup)
 (paid:paidSmallPage c m j=true):paidOwnerPage c m j=true:=by
 apply List.all_eq_true.mpr
 intro k hk
 exact actualTablePays _ _ _ _ (nr k) rfl (List.all_eq_true.mp paid k hk)
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.PublicNineGrid.FactoredOwners

end

-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
/- For each divisor of the labels, expand squared pair distances around the
centre of the grid. Pay a label price and a cell price to cover each radial
term and its two coordinate charges. A one-dimensional table then bounds
the squared sum of the coordinates plus these charges from below, separately
on each axis. For divisors 18 and 32 we instead check a joint table over the two remaining labels at every ordered pair of distinct available seats. The sum of the label and cell prices minus the guaranteed lower
bounds gives 1224128362/4096 as an upper bound on the original integer score.
An LP search produced the individual prices. Lean checks the inequalities
on the displayed integers independently of the search. -/
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79,35,39,47,19,29,11},#[0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1193573516859284400242428
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[11,19,29,35,39,47,59,71,79],#[31,0,31,1,31,2,31,3,31,4,31,31,31,5,31,6,31,7,31,31,31,8,31,9,31,10,31,11,31,31,31,12,31,13,31,31,31,14,31,31,31,15,31,16,31,17,31,31,31,18,31,19,31,20,31,21,31,22,31,31,31,23,31,24,31,25,31,26,31,27,31,31,31,28,31,29,31,30,31,31,31]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-244),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-238),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701]],(-170),1168,2^60⟩ ⟨dn3,true,#[#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701],#[(-4701),(-3526),(-2351),(-1175),0,1175,2351,3526,4701]],(-166),(-1183),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103],#[(-2103),(-1577),(-1051),(-526),0,526,1051,1577,2103]],(-100),1047,2^60⟩ ⟨dn4,true,#[#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388],#[(-5388),(-4041),(-2694),(-1347),0,1347,2694,4041,5388]],(-94),(-1347),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227]],(-82),(-3174),2^60⟩ ⟨dn5,true,#[#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828]],(-80),(-9828),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)],#[37101,27826,18551,9275,0,(-9275),(-18551),(-27826),(-37101)]],(-58),(-10361),2^60⟩ ⟨dn6,true,#[#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)],#[27522,20641,13761,6880,0,(-6880),(-13761),(-20641),(-27522)]],(-54),6877,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227],#[(-4227),(-3170),(-2113),(-1057),0,1057,2113,3170,4227]],(-88),(-4),2^60⟩ ⟨dn7,true,#[#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828],#[(-9828),(-7371),(-4914),(-2457),0,2457,4914,7371,9828]],(-88),0,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555],#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555],#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555],#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555],#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555],#[(-21555),(-16166),(-10777),(-5389),0,5389,10777,16166,21555]],(-62),37718,2^60⟩ ⟨dn8,true,#[#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)],#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)],#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)],#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)],#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)],#[17500,13125,8750,4375,0,(-4375),(-8750),(-13125),(-17500)]],(-46),4375,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650],#[(-41650),(-31237),(-20825),(-10412),0,10412,20825,31237,41650]],(-56),(-3),2^60⟩ ⟨dn9,true,#[#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646],#[(-35646),(-26735),(-17823),(-8912),0,8912,17823,26735,35646]],(-54),(-8915),2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-167349),(-173307),(-125412),(-118736),(-127066),(-169080),(-174724),(-35209)],#[0,(-5959),(-22343),(-70639),16600,(-76616),(-40853),(-66412),(-72370)],#[0,(-3449),187824,520985,658081,478733,156139,(-66412),(-72370)]],(-18),(-239720),2^60⟩ ⟨dn10,true,#[#[0,(-145781),(-150339),(-104393),(-98496),(-104458),(-140511),(-157194),14551],#[0,(-16384),(-43376),(-81979),7085,(-72151),(-24575),(-52930),(-75970)],#[0,488752,177781,518829,643720,464730,149845,(-60326),(-74734)]],(-16),(-206107),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,(-1870993),(-1948820),(-1947763),(-1937195),(-1945650),(-1944593),(-1862721),(-1925)],#[0,(-84075),(-83019),(-53422),(-67880),(-51361),(-78792),(-77735),(-5437)],#[0,(-4191),(-3134),19920,141871,5533,1093,2149,3647],#[0,69627,160958,3170,49886,5284,192053,87072,8454],#[0,(-179936),(-178880),(-158361),(-103392),(-155337),(-174653),(-173596),(-12522)],#[0,1057,8092,413854,634621,427693,46464,7397,8454],#[0,(-179418),(-178361),(-138217),(-124998),(-134845),(-174134),(-173077),(-11986)]],(-56),(-2373194),2^60⟩ ⟨dn11,true,#[#[0,(-1842650),(-1921557),(-1919895),(-1907836),(-1914981),(-1912524),(-1832424),82891],#[0,(-71292),(-69629),(-33276),(-55716),(-32929),(-60386),(-57929),60573],#[0,(-42544),(-17546),5539,111722,(-32467),62559,(-27802),(-18855)],#[0,65394,168318,8610,52858,12285,222612,107340,19988],#[0,(-157045),(-154588),(-123476),(-79821),(-121315),(-144760),(-142303),63961],#[0,423417,5350,422007,643434,441025,59471,17199,20877],#[0,(-154095),(-151638),(-105646),(-101832),(-101733),(-141810),(-139353),62439]],(-56),(-2294653),2^60⟩
def dn12 : Donors := ⟨#[23],#[11,35,47,59,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-535670),(-289910),(-76918),103306,250762,365450,447370,496522]],(-18),512906,2^60⟩ ⟨dn12,true,#[#[0,(-71063),109161,256617,371305,453225,502377,518761,502377]],(-14),518761,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,(-1794387),(-1847475),(-1830487),(-1825294),(-1828362),(-1845001),(-1785314),(-1326)],#[0,(-10277),(-5817),26557,(-5333),26942,(-4145),(-3060),(-1127)],#[0,(-43535),20591,29489,252735,28465,52965,(-36318),20374],#[0,82545,94211,4952,64479,6209,128086,103710,11084],#[0,(-159746),(-157813),(-116096),(-90117),(-113080),(-153586),(-153406),(-11633)],#[0,1077,122283,507521,715446,521348,165078,7418,9351]],(-48),(-2040058),2^60⟩ ⟨dn13,true,#[#[0,(-1766291),(-1820173),(-1803674),(-1796744),(-1797991),(-1814784),(-1756833),83083],#[0,1580,28806,60095,12514,58637,14742,16322,67486],#[0,(-35071),19909,53543,253611,62050,212901,(-20329),21190],#[0,69290,105155,10934,68322,14094,165432,133782,24096],#[0,(-137294),(-133960),(-83736),(-67023),(-81401),(-124132),(-122552),62243],#[0,505798,102409,495446,702042,517133,168637,16322,22342]],(-48),(-1945152),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-169554),(-168497),(-129478),(-113625),(-126360),(-164271),(-163214),(-10931)],#[0,17614,16535,17592,170009,21101,46559,47615,22876],#[0,1057,44039,485801,721522,501558,111741,8792,25040],#[0,135853,(-10913),324738,591992,319279,7736,11300,(-4573)],#[0,5720,229275,702753,962734,733677,284589,8792,9849]],(-40),(-146687),2^60⟩ ⟨dn14,true,#[#[0,(-147806),(-145349),(-97666),(-91231),(-95305),(-135521),(-133064),59894],#[0,16256,5989,55372,147473,10957,11011,15507,3231],#[0,389036,28830,491580,718754,500946,99981,14796,32350],#[0,206770,2511,363436,578031,341102,25033,16099,20919],#[0,622274,237320,719053,978417,758991,305041,14796,42075]],(-40),(-107257),2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,38261,61101,63615,89952,66790,60587,38467,(-23207)],#[0,83599,42815,118988,314990,104597,40365,87322,(-9362)],#[0,48709,60982,115754,246533,81734,40225,37410,(-9362)]],(-24),80590,2^60⟩ ⟨dn15,true,#[#[0,67274,91102,113708,114780,122862,100927,80528,57136],#[0,83554,41673,168824,322934,163845,87637,130901,53292],#[0,51598,69264,159816,260842,131999,80435,79269,53292]],(-24),168072,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-35901),(-108129),(-237094),(-207550),(-240318),(-122356),(-49330),(-35124)],#[0,34336,27508,(-10589),33053,(-12218),25689,17646,(-20975)],#[0,35651,29204,(-8757),29982,(-10385),28707,17868,(-20975)]],(-24),(-228525),2^60⟩ ⟨dn16,true,#[#[0,(-45270),46512,79599,131690,192143,293931,394194,480277],#[0,196932,377469,528853,698022,803606,967446,1148134,1329457],#[0,191815,370154,525851,692989,800604,964444,1143375,1329457]],(-38),2104646,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,(-1907225),(-2050680),(-2049487),(-2017508),(-2047014),(-2046453),(-1898509),(-432)],#[0,(-70305),(-67153),(-67441),(-47031),(-66078),(-63274),(-63497),(-1746)],#[0,(-521561),(-454710),(-520198),(-489429),(-517335),(-455550),(-515971),(-8906)],#[0,20067,75291,3142,29083,5615,83570,31061,8171]],(-32),(-2630149),2^60⟩ ⟨dn17,true,#[#[0,(-1879396),(-2023408),(-2021740),(-1989197),(-2016826),(-2015448),(-1869585),85815],#[0,(-42574),(-36142),(-37660),(-18531),(-37414),(-27632),(-31790),76006],#[0,(-495725),(-431136),(-495123),(-463707),(-490209),(-428322),(-489964),67127],#[0,14871,78288,4203,30512,9117,92495,51295,11385]],(-32),(-2545162),2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35,71],#[0,0,0,33450,184482,51277,82550,958780,0,964590,74363,693362,1501828,1857566,1496421,699243,128643,0,3132,691873,2290735,3830243,4424046,3827715,2281551,700593,117126,40945,1499856,3831254,6023383,6818867,6015947,3825283,1491183,44387,158631,1861773,4427012,6820363,7615934,6812912,4412221,1849192,218436,43733,1501552,3829273,6018933,6814409,6011494,3822934,1491994,57109,42010,691800,2284455,3825580,4415183,3823040,2275253,700745,0,912413,91162,693308,1495891,1853491,1497780,699380,0,927543,0,0,63708,40370,165612,64423,146906,905082,0],#[0,0,0,626015,961380,649233,70931,(-79278),0,(-111941),449733,2245915,3648827,4187541,3656349,2250393,573518,0,(-14170),2185716,4950271,7083569,7860126,7094138,4940343,2275163,162562,651804,3617040,7113555,9899278,10877432,9904961,7106986,3689813,703456,969362,4174788,7904926,10891784,11869939,10897453,7889547,4243809,1082163,677584,3640429,7133324,9916593,10894739,9922270,7126384,3712269,728824,58913,2221405,4979925,7114926,7887291,7125479,4969958,2310685,0,(-67606),551416,2339454,3736785,4277444,3751595,2343765,0,8752,0,0,156966,724486,1034837,746737,236276,(-37268),0],0,2,61036⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,(-1695677),(-1747014),(-1729621),(-1724193),(-1727536),(-1744540),(-1687290),(-9817)],#[0,10415,1237,11652,2473,13211,3710,9209,4947],#[0,(-327995),(-275286),(-326758),(-269672),(-324130),(-271648),(-324285),(-10684)],#[0,5498,1606,6735,17595,7972,31036,9209,30]],(-32),(-2062091),2^60⟩ ⟨dn19,true,#[#[0,(-1668555),(-1721116),(-1703346),(-1696885),(-1699101),(-1715728),(-1659790),82065],#[0,12206,7739,15240,5389,17595,10079,17749,11082],#[0,(-301829),(-249828),(-299475),(-243467),(-296441),(-236693),(-296069),66903],#[0,7164,7157,11854,23770,12226,59501,32586,5408]],(-32),(-1999943),2^60⟩
def dn20 : Donors := ⟨#[],#[19,39,59,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[],(-2),32768,2^60⟩ ⟨dn20,true,#[],0,0,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,40664,103571,142154,161903,146544,105808,37649,(-23207)],#[0,39980,97921,304654,429827,309557,102395,19222,(-6927)],#[0,91051,87429,145818,323496,134131,84979,99730,(-8550)]],(-24),153353,2^60⟩ ⟨dn21,true,#[#[0,74149,132175,186322,186731,200473,147963,79645,54248],#[0,201605,105854,325353,450718,339053,138817,59432,53292],#[0,91617,83200,190384,332157,191115,131439,144255,53292]],(-24),240023,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,(-11869),20550,78710,85663,82038,24777,(-5529),1699],#[0,26006,82968,87659,92158,92763,95856,35487,6724],#[0,18999,60618,217036,300235,222829,72877,21497,11444]],(-24),87233,2^60⟩ ⟨dn22,true,#[#[0,(-11542),23178,83753,102916,91399,33645,4739,20702],#[0,12028,71635,77142,91546,88089,99513,34249,(-7519)],#[0,158301,77232,229934,309500,229472,72585,18223,27405]],(-24),92828,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,(-1700744),(-1786818),(-1797921),(-1750391),(-1795448),(-1782591),(-1692240),(-32947)],#[0,(-718350),(-681463),(-692566),(-702629),(-689971),(-678989),(-711259),6215],#[0,(-404121),(-328887),(-380481),(-350309),(-377618),(-327039),(-399174),(-2309)]],(-24),(-2878559),2^60⟩ ⟨dn23,true,#[#[0,(-1668488),(-1757214),(-1767843),(-1717455),(-1763389),(-1748671),(-1659235),67452],#[0,(-699416),(-658214),(-668843),(-680089),(-668645),(-654505),(-686603),74750],#[0,(-385317),(-310402),(-360944),(-330562),(-356674),(-305314),(-378705),58890]],(-24),(-2804762),2^60⟩
def dn24 : Donors := ⟨#[23],#[47,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,753664,1441792,2064384,2621440,3112960,3538944,3899392,4194304]],(-24),4718592,2^60⟩ ⟨dn24,true,#[#[0,163840,262144,294912,262144,163840,0,(-229376),(-524288)]],(-6),294912,2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-342661),(-250545),(-319000),(-254914),(-314421),(-238162),(-328398),1031],#[0,67943,65820,147740,158761,158056,119747,142807,83300],#[0,77351,9044,113524,225042,160813,74864,156311,83300]],(-24),(-171614),2^60⟩ ⟨dn25,true,#[#[0,(-317307),(-228586),(-297571),(-235430),(-293337),(-220898),(-313116),60745],#[0,62141,78138,152360,162753,154841,136686,143986,78660],#[0,74446,2481,120547,216590,167050,72921,148912,77156]],(-24),(-158275),2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,319,112906,173802,175566,182106,120533,5782,(-2692)],#[0,30101,136778,167918,190735,173878,147431,38233,4094],#[0,14434,169767,450004,582194,455620,188217,9975,11423]],(-24),179660,2^60⟩ ⟨dn26,true,#[#[0,(-8020),76004,167539,186616,188143,119168,6722,(-6041)],#[0,36340,121942,156951,188952,168320,148758,37759,(-11574)],#[0,364437,168033,452762,579576,453555,183338,6722,26110]],(-24),175041,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,28340,43704,16559,(-7517),8746,2180,(-35595),(-98053)],#[0,(-18524),(-29721),5003,28565,(-17143),(-66441),(-114316),(-98053)],#[0,28895,46844,18058,(-7517),8746,3249,(-37119),(-98053)]],(-24),(-105570),2^60⟩ ⟨dn27,true,#[#[0,48825,75998,21110,28915,22685,45284,17442,(-57397)],#[0,32264,(-38682),25419,62013,12018,(-38277),(-51167),(-57397)],#[0,46326,77502,20939,28915,22685,45158,13844,(-57397)]],(-24),(-28482),2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-17872),(-64594),(-113746),(-97522),(-112151),(-56494),(-2895),40598],#[0,75525,103598,196885,260239,197325,105193,59885,40598]],(-16),40598,2^60⟩ ⟨dn28,true,#[#[0,(-5239),(-58827),(-94518),(-62935),(-32077),17075,73284,120989],#[0,91661,103913,217777,297451,259807,179815,131081,122549]],(-16),120988,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,(-1466341),(-1669375),(-1784063),(-1764726),(-1781589),(-1666241),(-1458443),(-115075)],#[0,(-564945),(-449596),(-323826),(-351772),(-320358),(-447123),(-559069),14611]],(-16),(-2116498),2^60⟩ ⟨dn29,true,#[#[0,(-1409586),(-1614031),(-1728485),(-1706312),(-1723330),(-1607827),(-1400062),64478],#[0,(-533999),(-418496),(-291807),(-320826),(-286689),(-413108),(-526410),111726]],(-16),(-2027139),2^60⟩
def dn30 : Donors := ⟨#[],#[29,59],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank30 : Tariff := .axes ⟨dn30,false,#[],0,0,2^60⟩ ⟨dn30,true,#[],0,0,2^60⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,(-1365432),(-1534446),(-1657326),(-1623943),(-1654852),(-1530277),(-1358058),(-111548)],#[0,(-489063),(-364488),(-241608),(-272517),(-237626),(-362014),(-483367),14688]],(-16),(-1896460),2^60⟩ ⟨dn31,true,#[#[0,(-1312866),(-1484030),(-1606485),(-1569154),(-1601522),(-1475488),(-1303326),56350],#[0,(-460716),(-334682),(-210487),(-244170),(-206799),(-329294),(-451921),104945]],(-16),(-1813324),2^60⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,0,0,(-140588),(-181393),(-392312),(-458311),368272,0,1422782,168633,508414,1101991,1273414,837679,(-43660),(-683413),0,341328,682820,1989932,3316017,3726034,3055167,1423409,(-212585),(-807473),374547,1452570,3494046,5473351,6085216,5207876,2931448,541165,(-907390),409176,1744499,4019948,6200506,6812434,5935062,3448642,829379,(-808109),372615,1449542,3486813,5463530,6075351,5197999,2923659,536431,(-909321),366419,673400,1972023,3299292,3704980,3038234,1404749,(-225228),0,1367850,185582,506629,1092252,1265033,834388,(-48917),0,121777,0,0,71770,(-146834),(-206447),(-399020),(-407361),306295,0],#[0,0,0,(-144576),(-183795),(-396312),(-462299),366018,0,1414566,165098,507310,1096700,1270105,832397,(-48930),(-686875),0,332584,679169,1988461,3310317,3722315,3049469,1417709,(-216528),(-815615),365724,1448803,3492412,5467480,6081322,5202009,2925575,537060,(-916212),404883,1745547,4023135,6199454,6813354,5934017,3447593,830092,(-812135),363793,1445788,3485197,5457681,6071479,5192154,2917804,532341,(-918144),356570,668459,1969262,3292303,3699971,3031249,1397760,(-230453),0,1360703,182929,506564,1088027,1262789,830172,(-53115),0,114684,0,0,71634,(-150822),(-209102),(-403008),(-411282),304051,0],0,0,(-543597)⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-82627),(-164547),(-406594),(-546692),(-384217),(-165022),(-75269),6683],#[0,89753,309485,513489,609202,517330,335816,89279,7359]],(-16),6651,2^60⟩ ⟨dn33,true,#[#[0,(-86690),(-166516),(-394627),(-514055),(-334844),(-241421),(-44889),37498],#[0,239945,289985,511552,608639,520568,354819,123721,41888]],(-16),37031,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-83848),(-149101),(-84099),(-80751),(-79355),(-144437),(-76130),(-2044)],#[0,74294,155803,68761,75433,73505,162540,81853,7718]],(-16),(-10594),2^60⟩ ⟨dn34,true,#[#[0,(-78672),(-147516),(-83619),(-82092),(-74716),(-137398),(-77535),1792],#[0,69196,149482,62716,75324,71619,161712,83173,1136]],(-16),(-12000),2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-118505),(-185341),(-410894),(-381201),(-403031),(-155790),(-110434),2620],#[0,98854,325589,500907,569663,513312,342144,106375,8071]],(-16),(-12130),2^60⟩ ⟨dn35,true,#[#[0,(-118685),(-189085),(-394559),(-381749),(-381446),(-180102),(-84573),25485],#[0,238230,325432,509570,585328,527040,353266,132416,36134]],(-16),13731,2^60⟩
def dn36 : Donors := ⟨#[],#[35,71],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank36 : Tariff := .axes ⟨dn36,false,#[],0,0,2^60⟩ ⟨dn36,true,#[],2,49152,2^60⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,(-1082275),(-1213233),(-1219384),(-1265253),(-1215624),(-1210761),(-1073192),(-100519)],#[0,(-280192),(-142378),(-125669),(-88131),(-121266),(-139916),(-271109),14557]],(-16),(-1353384),2^60⟩ ⟨dn37,true,#[#[0,(-1036277),(-1169368),(-1175364),(-1219255),(-1170378),(-1163979),(-1027194),37139],#[0,(-256398),(-119369),(-100622),(-64338),(-95651),(-113990),(-247315),89312]],(-16),(-1283593),2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-71931),(-137593),(-63865),(-131613),(-57609),(-131613),(-58043),15148],#[0,73191,146920,73033,150077,79013,158424,87079,15148]],(-16),15148,2^60⟩ ⟨dn38,true,#[#[0,(-73728),(-142785),(-69973),(-129545),(-55817),(-123985),(-50091),12024],#[0,62138,137209,67698,145400,81855,165855,89528,11881]],(-16),11881,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-104075),(-197386),(-490270),(-667438),(-483126),(-188586),(-97593),4335],#[0,98304,403159,670641,788997,674368,418956,104786,6482]],(-16),711,2^60⟩ ⟨dn39,true,#[#[0,(-103479),(-197433),(-487186),(-671388),(-481835),(-324264),(-61677),39318],#[0,368649,427478,706814,825159,710072,450959,140105,41801]],(-16),36626,2^60⟩
def dn40 : Donors := ⟨#[],#[39,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank40 : Tariff := .axes ⟨dn40,false,#[],2,65536,2^60⟩ ⟨dn40,true,#[],0,0,2^60⟩
def chart : Sheet := ⟨frame,1024,#[15070837,15726197,15969396,16619145,16172677,18125819,16213637,18109496,17632905,18491596,12431412,19537920,12693099,18494381,20121189,20351259,12104827,22840018,12892617,23674880,20062068,18888019,12663547,31930741,17627308,19560640,20260046,22952746,12615788,46268416,12954446,22747443,20042432,18483179,21039456,37580800,13978591,19261267,20709604,36966400,15070837,27450158,15070837,21626620,23968567,16135182,15070837,37785600,16213637,22722033,16998061,22265716,15070837,27227424,18368264,26376004,17713076,16279086,15070837,58851328,15070837,16579081,23849341,22740454,18515578,28351128,15070837,21329165,17330957,30317874,15070837,56492032,15070837,17410152,24549633,22177383,18478228,29993534,15070837,52559872,20260046],#[0,0,0,(-3370271),(-4352233),(-3353048),96140,6741701,0,6724202,(-2202176),(-7262552),(-9862854),(-10639929),(-9861142),(-7242896),(-2138580),0,1344,(-7265352),(-11347242),(-13207647),(-13743733),(-13202733),(-11341854),(-7235868),154988,(-3367751),(-9867644),(-13208122),(-14407285),(-14739061),(-14407285),(-13199219),(-9854831),(-3344453),(-4382662),(-10639929),(-13743733),(-14739061),(-15070837),(-14739061),(-13743733),(-10630846),(-4296467),(-3359483),(-9861537),(-13205648),(-14407285),(-14739061),(-14407285),(-13197106),(-9849617),(-3336185),49472,(-7256898),(-11344769),(-13203420),(-13743733),(-13198506),(-11339380),(-7227415),0,6683966,(-2181425),(-7249871),(-9855764),(-10630846),(-9846615),(-7230215),0,6728579,0,0,91794,(-3350177),(-4357584),(-3333665),187935,6704158,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=1224128362 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 122 119 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 987280 987280 85 83 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 441560 1131480 50 47 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 887600 2063880 41 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-7791280) (-5779536) 30 27 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 887600 2063880 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 4526480 (-3675000) 31 23 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 8746416 7485744 28 27 (by decide +kernel)
 have pay10 : (chart.purse 10).quickAccept chart.frame freeChairs 10 (chart.rate 10)=true := by decide +kernel
 have pay11 : (chart.purse 11).quickAccept chart.frame freeChairs 11 (chart.rate 11)=true := by decide +kernel
 have pay12 : (chart.purse 12).quickAccept chart.frame freeChairs 12 (chart.rate 12)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay9
 · exact pay10
 · exact pay11
 · exact pay12

theorem settledOriginalDivisors3 : paidDivisorPage chart freeChairs 3=true := by
 have pay13 : (chart.purse 13).quickAccept chart.frame freeChairs 13 (chart.rate 13)=true := by decide +kernel
 have pay14 : (chart.purse 14).quickAccept chart.frame freeChairs 14 (chart.rate 14)=true := by decide +kernel
 have pay15 : (chart.purse 15).quickAccept chart.frame freeChairs 15 (chart.rate 15)=true := by decide +kernel
 have pay16 : (chart.purse 16).quickAccept chart.frame freeChairs 16 (chart.rate 16)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay13
 · exact pay14
 · exact pay15
 · exact pay16

theorem settledOriginalDivisors4 : paidDivisorPage chart freeChairs 4=true := by
 have pay17 : (chart.purse 17).quickAccept chart.frame freeChairs 17 (chart.rate 17)=true := by decide +kernel
 have pay18 : (chart.purse 18).quickAccept chart.frame freeChairs 18 (chart.rate 18)=true := by decide +kernel
 have pay19 : (chart.purse 19).quickAccept chart.frame freeChairs 19 (chart.rate 19)=true := by decide +kernel
 have pay20 : (chart.purse 20).quickAccept chart.frame freeChairs 20 (chart.rate 20)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay17
 · exact pay18
 · exact pay19
 · exact pay20

theorem settledOriginalDivisors5 : paidDivisorPage chart freeChairs 5=true := by
 have pay21 : (chart.purse 21).quickAccept chart.frame freeChairs 21 (chart.rate 21)=true := by decide +kernel
 have pay22 : (chart.purse 22).quickAccept chart.frame freeChairs 22 (chart.rate 22)=true := by decide +kernel
 have pay23 : (chart.purse 23).quickAccept chart.frame freeChairs 23 (chart.rate 23)=true := by decide +kernel
 have pay24 : (chart.purse 24).quickAccept chart.frame freeChairs 24 (chart.rate 24)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay21
 · exact pay22
 · exact pay23
 · exact pay24

theorem settledOriginalDivisors6 : paidDivisorPage chart freeChairs 6=true := by
 have pay25 : (chart.purse 25).quickAccept chart.frame freeChairs 25 (chart.rate 25)=true := by decide +kernel
 have pay26 : (chart.purse 26).quickAccept chart.frame freeChairs 26 (chart.rate 26)=true := by decide +kernel
 have pay27 : (chart.purse 27).quickAccept chart.frame freeChairs 27 (chart.rate 27)=true := by decide +kernel
 have pay28 : (chart.purse 28).quickAccept chart.frame freeChairs 28 (chart.rate 28)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay25
 · exact pay26
 · exact pay27
 · exact pay28

theorem settledOriginalDivisors7 : paidDivisorPage chart freeChairs 7=true := by
 have pay29 : (chart.purse 29).quickAccept chart.frame freeChairs 29 (chart.rate 29)=true := by decide +kernel
 have pay30 : (chart.purse 30).quickAccept chart.frame freeChairs 30 (chart.rate 30)=true := by decide +kernel
 have pay31 : (chart.purse 31).quickAccept chart.frame freeChairs 31 (chart.rate 31)=true := by decide +kernel
 have pay32 : (chart.purse 32).quickAccept chart.frame freeChairs 32 (chart.rate 32)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay29
 · exact pay30
 · exact pay31
 · exact pay32

theorem settledOriginalDivisors8 : paidDivisorPage chart freeChairs 8=true := by
 have pay33 : (chart.purse 33).quickAccept chart.frame freeChairs 33 (chart.rate 33)=true := by decide +kernel
 have pay34 : (chart.purse 34).quickAccept chart.frame freeChairs 34 (chart.rate 34)=true := by decide +kernel
 have pay35 : (chart.purse 35).quickAccept chart.frame freeChairs 35 (chart.rate 35)=true := by decide +kernel
 have pay36 : (chart.purse 36).quickAccept chart.frame freeChairs 36 (chart.rate 36)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay33
 · exact pay34
 · exact pay35
 · exact pay36

theorem settledOriginalDivisors9 : paidDivisorPage chart freeChairs 9=true := by
 have pay37 : (chart.purse 37).quickAccept chart.frame freeChairs 37 (chart.rate 37)=true := by decide +kernel
 have pay38 : (chart.purse 38).quickAccept chart.frame freeChairs 38 (chart.rate 38)=true := by decide +kernel
 have pay39 : (chart.purse 39).quickAccept chart.frame freeChairs 39 (chart.rate 39)=true := by decide +kernel
 have pay40 : (chart.purse 40).quickAccept chart.frame freeChairs 40 (chart.rate 40)=true := by decide +kernel
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay37
 · exact pay38
 · exact pay39
 · exact pay40

theorem accountedOriginalOwners0 : paidOwnerPage chart freeChairs 0=true ∧ (∀k:Fin 9,chart.contributors (tile 0 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 0 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 0 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners1 : paidOwnerPage chart freeChairs 1=true ∧ (∀k:Fin 9,chart.contributors (tile 1 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 1 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 1 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners2 : paidOwnerPage chart freeChairs 2=true ∧ (∀k:Fin 9,chart.contributors (tile 2 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 2 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 2 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners3 : paidOwnerPage chart freeChairs 3=true ∧ (∀k:Fin 9,chart.contributors (tile 3 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 3 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 3 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners4 : paidOwnerPage chart freeChairs 4=true ∧ (∀k:Fin 9,chart.contributors (tile 4 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 4 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 4 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners5 : paidOwnerPage chart freeChairs 5=true ∧ (∀k:Fin 9,chart.contributors (tile 5 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 5 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 5 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners6 : paidOwnerPage chart freeChairs 6=true ∧ (∀k:Fin 9,chart.contributors (tile 6 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 6 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 6 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners7 : paidOwnerPage chart freeChairs 7=true ∧ (∀k:Fin 9,chart.contributors (tile 7 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 7 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 7 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem accountedOriginalOwners8 : paidOwnerPage chart freeChairs 8=true ∧ (∀k:Fin 9,chart.contributors (tile 8 k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile 8 k)=true)) :=
 ⟨FactoredOwners.smallPageCorrect chart freeChairs 8 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem oneSparsePhysicalKernel : allPayments chart freeChairs ∧ decide chart.exactMenu=true := by
 constructor
 · constructor
   · intro j
     fin_cases j
     · exact accountedOriginalOwners0.1
     · exact accountedOriginalOwners1.1
     · exact accountedOriginalOwners2.1
     · exact accountedOriginalOwners3.1
     · exact accountedOriginalOwners4.1
     · exact accountedOriginalOwners5.1
     · exact accountedOriginalOwners6.1
     · exact accountedOriginalOwners7.1
     · exact accountedOriginalOwners8.1
   · intro j
     fin_cases j
     · exact settledOriginalDivisors0
     · exact settledOriginalDivisors1
     · exact settledOriginalDivisors2
     · exact settledOriginalDivisors3
     · exact settledOriginalDivisors4
     · exact settledOriginalDivisors5
     · exact settledOriginalDivisors6
     · exact settledOriginalDivisors7
     · exact settledOriginalDivisors8
     · exact settledOriginalDivisors9
 · apply decide_eq_true
   have test(j k:Fin 9):chart.contributors (tile j k)=(Icc 1 40).filter (fun d=>(chart.purse d).pays (tile j k)=true):=by
    fin_cases j
    · exact accountedOriginalOwners0.2 k
    · exact accountedOriginalOwners1.2 k
    · exact accountedOriginalOwners2.2 k
    · exact accountedOriginalOwners3.2 k
    · exact accountedOriginalOwners4.2 k
    · exact accountedOriginalOwners5.2 k
    · exact accountedOriginalOwners6.2 k
    · exact accountedOriginalOwners7.2 k
    · exact accountedOriginalOwners8.2 k
   intro i
   let j:Fin 9 := ⟨i.val/9,by omega⟩
   let k:Fin 9 := ⟨i.val%9,Nat.mod_lt _ (by decide)⟩
   have e:tile j k=i:=Fin.ext (by dsimp [tile,j,k]; omega)
   exact e ▸ test j k
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832
end
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832
open Finset PublicNineGrid
theorem bound : ∀ q : Fin 81 ≃ Fin 9 × Fin 9, q 59 = (0,0) → q 71 = (0,8) → q 79 = (8,0) →
   let w := q.trans finProdFinEquiv
   w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 70 → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) ≤ 298859 := by
 intro q a b c
 let w := q.trans finProdFinEquiv
 change w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 70 → _
 intro h35 h39 h47 h19 h29 h11
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have he : chart.frame.holds w := by
  intro i hi
  change i ∈ ({59,71,79,35,39,47,19,29,11} : Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ra
  · exact rb
  · exact rc
  · exact h35
  · exact h39
  · exact h47
  · exact h19
  · exact h29
  · exact h11
 have cap := PublicNineGrid.originalBound chart freeChairs 298859 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) w he (fun i => by
   have rest : ∀ u v : Fin 81, chart.extra u v = true := by decide +kernel
   exact rest i (w i))
 have same := DelacorteNinePhysical.scorePaysTheRealSalary w
 have real : DelacorteNinePhysical.physical w = OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := DelacorteNinePhysical.unflatten q
 rw [← real]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro q a b c
  exact fun r s t u v z => le_trans
    (ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedTile70Q1832.bound q a b c r s t u v z)
    (by decide : (298859 : ℕ) ≤ 298861)
