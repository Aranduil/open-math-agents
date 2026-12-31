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
on each axis. The sum of the label and cell prices minus the guaranteed lower
bounds gives 1224080282/4096 as an upper bound on the original integer score.
An LP search produced the individual prices. Lean checks the inequalities
on the displayed integers independently of the search. -/
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79,35,39,47,19,29,11,69},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194754099472802556804732
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,73,75,77],#[11,19,29,35,39,47,59,69,71,79],#[30,0,30,1,30,2,30,3,30,4,30,30,30,5,30,6,30,7,30,30,30,8,30,9,30,10,30,11,30,30,30,12,30,13,30,30,30,14,30,30,30,15,30,16,30,17,30,30,30,18,30,19,30,20,30,21,30,22,30,30,30,23,30,24,30,25,30,26,30,30,30,30,30,27,30,28,30,29,30,30,30]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646],#[(-4646),(-3485),(-2323),(-1162),0,1162,2323,3485,4646]],(-248),4634,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-222),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088],#[(-9088),(-6816),(-4544),(-2272),0,2272,4544,6816,9088]],(-174),6816,2^60⟩ ⟨dn3,true,#[#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333]],(-164),(-1675),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356],#[(-6356),(-4767),(-3178),(-1589),0,1589,3178,4767,6356]],(-104),6356,2^60⟩ ⟨dn4,true,#[#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333],#[(-3333),(-2500),(-1666),(-833),0,833,1666,2500,3333]],(-92),(-1672),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,74],#[19,29,39,59,69,79],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,10,10,10,10,10,3,10,10,10,10,10,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,9,10,10,10,10,10,10]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655],#[(-6655),(-4991),(-3327),(-1664),0,1664,3327,4991,6655]],(-82),1660,2^60⟩ ⟨dn5,true,#[#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549],#[(-4549),(-3412),(-2274),(-1137),0,1137,2274,3412,4549]],(-66),(-7965),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)],#[98304,73728,49152,24576,0,(-24576),(-49152),(-73728),(-98304)]],(-62),(-90112),2^60⟩ ⟨dn6,true,#[#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891],#[(-36891),(-27668),(-18445),(-9223),0,9223,18445,27668,36891]],(-52),(-19479),2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,76],#[69],#[10,10,10,10,10,10,0,10,10,10,10,10,10,1,10,10,10,10,10,10,2,10,10,10,10,10,10,3,10,10,10,10,10,10,4,10,10,10,10,10,10,5,10,10,10,10,10,10,6,10,10,10,10,10,10,7,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,10,10,9,10,10,10,10]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656],#[(-6656),(-4992),(-3328),(-1664),0,1664,3328,4992,6656]],(-88),6656,2^60⟩ ⟨dn7,true,#[#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549],#[(-4549),(-3411),(-2274),(-1137),0,1137,2274,3411,4549]],(-74),(-3416),2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218],#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218],#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218],#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218],#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218],#[(-28218),(-21163),(-14109),(-7054),0,7054,14109,21163,28218]],(-62),49378,2^60⟩ ⟨dn8,true,#[#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)],#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)],#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)],#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)],#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)],#[30615,22961,15308,7654,0,(-7654),(-15308),(-22961),(-30615)]],(-46),7651,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992],#[(-42992),(-32244),(-21496),(-10748),0,10748,21496,32244,42992]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357],#[(-36357),(-27268),(-18179),(-9089),0,9089,18179,27268,36357]],(-54),(-9092),2^60⟩
def dn10 : Donors := ⟨#[9,49],#[19,29,39,59,69,79],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-192399),(-202766),(-153614),(-130172),(-148532),(-181233),(-183997),32759],#[0,33847,53605,47468,83680,3465,56655,91962,60461]],(-18),(-133766),2^60⟩ ⟨dn10,true,#[#[0,(-113303),(-129687),(-133835),(-196529),(-244311),(-349025),(-511058),(-215534)],#[0,(-16384),(-53590),(-145054),(-215676),(-355359),(-450977),(-625460),(-787992)]],(-2),(-113303),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,(-1860850),(-1931229),(-1929351),(-1917335),(-1924808),(-1922536),(-1836690),31967],#[0,(-76982),(-74710),(-45922),(-61506),(-41983),(-65623),(-63351),17654],#[0,(-10849),4919,21425,128519,4517,10972,2782,5054],#[0,62855,165698,6816,27151,11360,197863,89118,18176],#[0,(-163456),(-161184),(-137334),(-85752),(-127228),(-139739),(-149822),20089],#[0,2272,10567,379033,621170,482157,74571,15904,18176],#[0,(-166413),(-164141),(-122560),(-107711),(-110630),(-142537),(-152781),20106]],(-56),(-2299342),2^60⟩ ⟨dn11,true,#[#[0,(-1839502),(-1911841),(-1911008),(-1900663),(-1909260),(-1908508),(-1828307),131132],#[0,(-49411),(-48578),(-13615),(-36702),(-12929),(-45245),(-44412),84612],#[0,(-7135),(-6301),(-5469),123711,(-3803),72501,(-2136),44926],#[0,79793,174182,2500,43631,4166,209961,67728,6665],#[0,(-135628),(-138436),(-112765),(-68565),(-105478),(-135103),(-134270),110546],#[0,420068,1666,391401,581754,386946,4999,5832,6665],#[0,(-130137),(-133089),(-91541),(-91551),(-84795),(-129757),(-128924),108458]],(-56),(-2223251),2^60⟩
def dn12 : Donors := ⟨#[23],#[11,35,47,59,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-686311),(-375015),(-96487),149273,362265,542489,689945,804633]],(-22),952089,2^60⟩ ⟨dn12,true,#[#[0,(-305),147151,261839,343759,392911,409295,392911,343759]],(-12),409295,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,(-1785900),(-1835016),(-1812141),(-1813176),(-1807453),(-1824013),(-1761650),31505],#[0,4186,2631,37437,11926,77684,13634,34669,36270],#[0,(-42215),18524,31900,241107,69612,53540,(-28581),22306],#[0,60035,88860,6817,43884,15189,132026,110950,16265],#[0,(-143565),(-139379),(-96219),(-71084),(-85466),(-118246),(-129932),20240],#[0,(-43874),74651,439953,656850,528868,146668,(-30240),(-26054)]],(-48),(-2019583),2^60⟩ ⟨dn13,true,#[#[0,(-1762535),(-1818927),(-1799829),(-1794776),(-1797106),(-1815594),(-1752206),134488],#[0,(-3373),19195,54816,(-2787),55290,(-1121),(-2203),69630],#[0,(-27170),37902,45030,227674,41233,205260,(-26000),59990],#[0,75794,108142,584,45046,2252,149313,79745,2836],#[0,(-115786),(-117022),(-71994),(-54814),(-64194),(-113690),(-114771),108093],#[0,511310,70892,437341,618807,434720,65085,3917,2836]],(-48),(-1959154),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55],#[69],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-152446),(-150733),(-106126),(-84574),(-96160),(-129201),(-127105),27518],#[0,10530,35106,59169,245655,187040,126339,129362,103858],#[0,33342,58908,446806,706949,580884,191623,101762,105608],#[0,122013,63324,366015,588732,456050,126338,128434,111014]],(-40),100995,2^60⟩ ⟨dn14,true,#[#[0,(-116109),(-137353),(-88136),(-82968),(-85914),(-134020),(-141518),85910],#[0,52769,(-29644),31586,102921,(-36752),(-72131),(-96707),(-150927)],#[0,349422,3333,396972,578978,349788,(-59862),(-96707),(-117950)],#[0,174959,3333,266493,433759,232171,(-72131),(-73118),(-117950)]],(-26),(-260371),2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,71377,95198,90445,94438,153723,88138,52005,5147],#[0,61400,16376,110172,294617,202744,16390,28995,(-66249)],#[0,22030,6665,93584,228171,206660,54674,(-7271),(-66249)]],(-24),28188,2^60⟩ ⟨dn15,true,#[#[0,69246,89546,132381,115530,149960,89570,67919,78256],#[0,143241,41415,192081,330640,193129,75904,84591,54333],#[0,121126,(-5919),127079,226896,108944,28872,258,(-10754)]],(-24),104776,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-47952),(-110073),(-225591),(-192823),169331,(-110087),(-55467),(-11943)],#[0,32768,101675,50363,117514,97162,161807,111336,144104],#[0,32768,100387,50819,118902,98384,163056,111336,144104]],(-24),(-48719),2^60⟩ ⟨dn16,true,#[#[0,102340,203639,225226,258696,339002,437865,531871,638415],#[0,202036,333122,478175,646104,767379,931219,1074082,1236471],#[0,192720,325155,468018,634635,757222,921062,1066115,1237130]],(-38),2168724,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,(-1908933),(-2043273),(-2042184),(-2009473),(-2037640),(-2035551),(-1885018),22795],#[0,(-45856),(-35623),(-41312),(-25941),(-38134),(-22597),(-33590),31489],#[0,(-512071),(-444983),(-508893),(-478626),(-501221),(-441470),(-501171),14948],#[0,17137,78180,6632,24317,11176,92561,38786,15444]],(-32),(-2578035),2^60⟩ ⟨dn17,true,#[#[0,(-1880464),(-2019284),(-2018722),(-1986400),(-2016514),(-2015952),(-1870054),161167],#[0,(-22793),(-16472),(-22147),(-5795),(-21476),(-19832),(-19269),99966],#[0,(-490263),(-426094),(-488056),(-458343),(-482054),(-424452),(-485177),117170],#[0,23733,75919,2316,24549,4523,76386,21812,9185]],(-32),(-2523731),2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-24037),(-48613),(-49543),82640,50878,55305,79881,109937],#[0,21489,68657,351278,532949,440645,180413,125407,101370]],(-16),101370,2^60⟩ ⟨dn18,true,#[#[0,16933,(-90389),(-104916),(-25275),(-96278),(-87754),(-63178),(-70507)],#[0,225615,41134,293006,420732,258342,7207,(-63178),(-87754)]],(-14),(-63178),2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,(-1694197),(-1743459),(-1718148),(-1717382),(-1715223),(-1732456),(-1670800),23516],#[0,11800,(-1606),24920,8564,43249,9397,15652,18633],#[0,(-315787),(-256173),(-314955),(-257361),(-304784),(-238074),(-304886),14836],#[0,6255,7872,7087,10068,21114,36155,17155,3749]],(-32),(-2032695),2^60⟩ ⟨dn19,true,#[#[0,(-1668049),(-1720146),(-1697111),(-1697282),(-1696051),(-1716813),(-1659076),152745],#[0,19423,(-139),23116,3333,25160,3194,16408,13197],#[0,(-293771),(-238781),(-293910),(-237732),(-287656),(-234212),(-290577),110141],#[0,13214,17944,13075,14731,17289,63066,16408,(-3154)]],(-32),(-1994315),2^60⟩
def dn20 : Donors := ⟨#[],#[19,39,59,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[],(-2),32768,2^60⟩ ⟨dn20,true,#[],0,0,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,66359,117586,168683,192225,254016,130851,47882,2000],#[0,25487,77436,311815,431549,327006,77092,(-46967),(-38872)],#[0,78514,56397,125081,310660,284245,130851,51851,(-59189)]],(-24),133036,2^60⟩ ⟨dn21,true,#[#[0,109009,156853,231840,217197,259327,178189,126962,109167],#[0,205476,92177,351481,483920,395456,185036,128485,138630],#[0,206511,154482,273856,403513,277885,179713,156387,138630]],(-24),355826,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,(-10267),22506,82505,101196,91814,37780,(-7252),7274],#[0,18765,77607,82403,91825,99293,95240,26207,(-6694)],#[0,35268,77060,217636,304078,244371,84132,13300,19905]],(-24),92040,2^60⟩ ⟨dn22,true,#[#[0,(-590),28817,82734,95181,94978,33365,2232,33989],#[0,34481,91426,90438,96137,107985,113182,45767,19979],#[0,151438,61421,213366,288480,218422,76851,35891,20369]],(-24),110216,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,(-1712420),(-1790822),(-1800385),(-1750105),(-1795841),(-1782646),(-1689554),(-20594)],#[0,(-721806),(-681218),(-690781),(-700333),(-684480),(-674862),(-704884),19831],#[0,(-401809),(-326357),(-376338),(-346968),(-368059),(-318429),(-390908),14274]],(-24),(-2872512),2^60⟩ ⟨dn23,true,#[#[0,(-1671368),(-1753357),(-1763447),(-1713932),(-1761694),(-1750024),(-1661625),194173],#[0,(-698328),(-658739),(-668829),(-679581),(-663196),(-655406),(-688242),152595],#[0,(-382237),(-307987),(-357737),(-329042),(-350984),(-304277),(-377151),119870]],(-24),(-2799337),2^60⟩
def dn24 : Donors := ⟨#[23],#[47,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,753664,1441792,2064384,2621440,3112960,3538944,3899392,4194304]],(-24),4718592,2^60⟩ ⟨dn24,true,#[#[0,163840,262144,294912,262144,163840,0,(-229376),(-524288)]],(-6),294912,2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-333963),(-259249),(-325255),(-263340),(-318954),(-234934),(-310618),22901],#[0,9716,(-25693),25346,60613,81064,22103,109452,35729],#[0,80912,55718,137178,252012,254961,151238,131732,85984]],(-24),(-229555),2^60⟩ ⟨dn25,true,#[#[0,(-316453),(-250107),(-280853),(-212841),(-269592),(-184327),(-269592),152305],#[0,81920,89532,123957,292605,343406,452223,501364,688649],#[0,173546,197970,296708,381967,341743,234287,319368,259457]],(-24),46615,2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,(-3268),90931,152232,151137,184846,108117,(-20183),(-14093)],#[0,27815,121684,153776,167729,157269,128114,14585,(-4783)],#[0,(-9041),133110,401066,538356,447379,163913,(-31009),(-24248)]],(-24),126259,2^60⟩ ⟨dn26,true,#[#[0,27153,85463,180171,187442,199872,120622,29977,29756],#[0,60370,124595,154158,187216,171704,151238,50109,14239],#[0,361385,131496,415108,536026,416457,145024,31907,20370]],(-24),201681,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,68942,116572,61174,98919,152957,101786,(-4648),(-70673)],#[0,32668,42911,357340,529049,406053,33588,(-129787),(-75750)],#[0,71699,116884,61174,98919,152957,95386,(-75),(-70673)]],(-24),23169,2^60⟩ ⟨dn27,true,#[#[0,86630,136185,134916,127685,160354,122422,50197,44816],#[0,300109,37370,403943,570240,421039,72864,12147,44816],#[0,87302,137206,132904,127685,160354,120664,52840,44816]],(-24),172501,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-23167),(-32776),(-81928),(-112246),(-102414),(-79327),(-127600),(-87955)],#[0,66812,(-8628),131850,211558,130074,(-55180),(-64788),(-87955)]],(-16),(-87956),2^60⟩ ⟨dn28,true,#[#[0,59269,56849,23668,58961,121248,167988,224490,273642],#[0,121093,105654,279005,392979,344158,216792,237225,273642]],(-16),273641,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,(-1509742),(-1708331),(-1822347),(-1799049),(-1816792),(-1701482),(-1494018),(-141080)],#[0,(-587007),(-471697),(-345195),(-374753),(-337727),(-465422),(-575446),4941]],(-16),(-2173802),2^60⟩ ⟨dn29,true,#[#[0,(-1405156),(-1605267),(-1719454),(-1697178),(-1716572),(-1601935),(-1396094),326724],#[0,(-533735),(-419047),(-292830),(-323804),(-286117),(-415714),(-527370),274732]],(-16),(-2020982),2^60⟩
def dn30 : Donors := ⟨#[],#[29,59],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank30 : Tariff := .axes ⟨dn30,false,#[],0,0,2^60⟩ ⟨dn30,true,#[],0,0,2^60⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,(-1405566),(-1569826),(-1691792),(-1652222),(-1686350),(-1562052),(-1389222),(-133956)],#[0,(-508955),(-384658),(-261778),(-295905),(-253656),(-378301),(-498474),7273]],(-16),(-1948128),2^60⟩ ⟨dn31,true,#[#[0,(-1307198),(-1472903),(-1595238),(-1557417),(-1592342),(-1469570),(-1299027),305198],#[0,(-459828),(-336948),(-214176),(-249101),(-206490),(-333615),(-454566),258085]],(-16),(-1806518),2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-46605),(-75978),(-152136),(-69215),(-27893),(-66897),(-142453),(-189058)],#[0,(-46605),(-81291),(-160217),(-78001),(-35772),(-74538),(-142453),(-189058)]],(-16),(-189058),2^60⟩ ⟨dn32,true,#[#[0,(-53454),(-193421),(-367484),(-431061),(-622167),(-687703),(-859576),(-984984)],#[0,(-51735),(-191928),(-363801),(-426866),(-618484),(-684020),(-858083),(-984332)]],(-16),(-985968),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-83397),(-164141),(-406913),(-535209),(-343214),(-149979),(-69110),12117],#[0,81227,274039,501647,601518,519315,344276,95514,13594]],(-16),12117,2^60⟩ ⟨dn33,true,#[#[0,(-82995),(-164915),(-354609),(-516719),(-337062),(-247504),(-80252),4174],#[0,213584,256811,476412,569949,476884,274358,84663,2743]],(-16),1668,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-79486),(-150476),(-88515),(-61698),(-81194),(-140895),(-83448),(-8879)],#[0,69344,145980,63283,47419,70603,158479,74256,(-3962)]],(-16),(-17912),2^60⟩ ⟨dn34,true,#[#[0,(-73919),(-142069),(-80049),(-63750),(-63043),(-128579),(-66831),14114],#[0,72716,150151,61748,66988,78754,162071,80210,7509]],(-16),(-1295),2^60⟩
def dn35 : Donors := ⟨#[34],#[69],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,308316,1586268,2667612,3552348,4240476,4731996,5026908,5125212]],(-16),5125212,2^60⟩ ⟨dn35,true,#[#[0,(-13875),(-112179),(-407091),(-898611),(-1586739),(-2471475),(-3552819),(-4830771)]],(-2),(-13875),2^60⟩
def dn36 : Donors := ⟨#[],#[35,71],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank36 : Tariff := .axes ⟨dn36,false,#[],0,0,2^60⟩ ⟨dn36,true,#[],2,49152,2^60⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,(-1116381),(-1242390),(-1246304),(-1289193),(-1238284),(-1233217),(-1093735),(-114601)],#[0,(-294172),(-156010),(-138602),(-100995),(-129189),(-147798),(-273807),15649]],(-16),(-1390188),2^60⟩ ⟨dn37,true,#[#[0,(-1030916),(-1160603),(-1167292),(-1209536),(-1160337),(-1157270),(-1020831),261208],#[0,(-254819),(-118380),(-102164),(-66114),(-93178),(-115047),(-244734),209449]],(-16),(-1275650),2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-74463),(-149541),(-78082),(-134214),(-53302),(-134467),(-61667),6998],#[0,68665,143506,67737,141213,86847,162746,82812,7733]],(-16),6998,2^60⟩ ⟨dn38,true,#[#[0,(-40217),(-113945),(-50222),(-109397),(-33837),(-109397),(-31096),44453],#[0,78301,155672,78301,155059,93055,170141,82849,42632]],(-16),42632,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-104378),(-197656),(-490417),(-672328),(-466236),(-181294),(-90093),1771],#[0,88404,383090,662190,786069,685965,421683,102690,4386]],(-16),(-1689),2^60⟩ ⟨dn39,true,#[#[0,(-102293),(-194921),(-471042),(-651681),(-447237),(-324410),(-95721),8120],#[0,340016,357346,645630,761806,647394,383376,104876,6571]],(-16),2582,2^60⟩
def dn40 : Donors := ⟨#[],#[39,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank40 : Tariff := .axes ⟨dn40,false,#[],2,65536,2^60⟩ ⟨dn40,true,#[],0,0,2^60⟩
def chart : Sheet := ⟨frame,1024,#[15101180,15756540,15999407,16653350,16204208,18192110,16245167,18149469,17662276,18516122,12489833,18452480,12744431,18565349,20173532,20512160,12146678,22771263,12934769,23674880,20140981,18949717,12695363,32188636,17694572,19595249,20408348,23025127,12617702,46268416,12962429,22478283,20082155,18562102,26134939,37580800,13995381,19305966,20727756,36966400,15101180,27430400,15101180,21645509,23965317,16170205,15101180,37785600,16245167,22732355,17048069,22264370,15101180,27366667,18431567,26370799,17766180,16291738,15101180,58851328,15101180,16591949,23912347,22471809,18579368,28319079,15101180,21338107,17370571,36966400,15101180,56492032,15101180,17434236,24668905,22201003,18540452,29874202,15101180,52559872,20408348],#[0,0,0,(-3390454),(-4407495),(-3369575),76533,0,0,6741294,(-2212486),(-7292404),(-9904804),(-10681105),(-9885667),(-7284522),(-2199745),0,(-19986),(-7286437),(-11384869),(-13239072),(-13774076),(-13236797),(-11381536),(-7278616),136272,(-3378851),(-9900956),(-13238545),(-14437628),(-14769404),(-14437628),(-13233996),(-9890870),(-3355111),(-4423870),(-10675298),(-13774076),(-14769404),(-15101180),(-14769404),(-13774076),(-10665212),(-4299674),(-3361485),(-9886242),(-13234001),(-14437628),(-14769404),(-14437628),(-13230668),(-9878048),0,42353,(-7253603),(-11373867),(-13230896),(-13771753),(-13229143),(-11370534),(-7249608),0,6620389,(-2023194),(-7268788),(-9880273),(-10655920),(-9871854),(-7260907),(-2158195),6730613,0,0,114811,(-3356967),(-4374008),(-3336088),127752,6722981,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=1224080282 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 975744 0 124 111 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 1908480 699888 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 1334760 699888 52 46 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 1397480 955248 41 33 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-20643840) 7747040 32 25 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 1397760 955200 44 37 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 5925780 (-6429192) 31 23 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 9028320 7635040 28 27 (by decide +kernel)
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
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7
end
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7
open Finset PublicNineGrid
theorem bound : ∀ q : Fin 81 ≃ Fin 9 × Fin 9, q 59 = (0,0) → q 71 = (0,8) → q 79 = (8,0) →
   let w := q.trans finProdFinEquiv
   w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 7 → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) ≤ 298847 := by
 intro q a b c
 let w := q.trans finProdFinEquiv
 change w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 7 → _
 intro h35 h39 h47 h19 h29 h11 h69
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have he : chart.frame.holds w := by
  intro i hi
  change i ∈ ({59,71,79,35,39,47,19,29,11,69} : Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ra
  · exact rb
  · exact rc
  · exact h35
  · exact h39
  · exact h47
  · exact h19
  · exact h29
  · exact h11
  · exact h69
 have cap := PublicNineGrid.originalBound chart freeChairs 298847 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) w he (fun i => by
   have rest : ∀ u v : Fin 81, chart.extra u v = true := by decide +kernel
   exact rest i (w i))
 have same := DelacorteNinePhysical.scorePaysTheRealSalary w
 have real : DelacorteNinePhysical.physical w = OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := DelacorteNinePhysical.unflatten q
 rw [← real]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7

-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
/- For each divisor of the labels, expand squared pair distances around the
centre of the grid. Pay a label price and a cell price to cover each radial
term and its two coordinate charges. A one-dimensional table then bounds
the squared sum of the coordinates plus these charges from below, separately
on each axis. The sum of the label and cell prices minus the guaranteed lower
bounds gives 1224069537/4096 as an upper bound on the original integer score.
An LP search produced the individual prices. Lean checks the inequalities
on the displayed integers independently of the search. -/
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79,35,39,47,19,29,11,69},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194754099472802556804348
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,73,75,77],#[11,19,29,35,39,47,59,69,71,79],#[30,0,30,1,30,2,30,3,30,4,30,30,30,5,30,6,30,7,30,30,30,8,30,9,30,10,30,11,30,30,30,12,30,13,30,30,30,14,30,30,30,15,30,16,30,17,30,30,30,18,30,19,30,20,30,21,30,22,30,30,30,23,30,24,30,25,30,26,30,30,30,30,30,27,30,28,30,29,30,30,30]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-246),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-236),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989]],(-174),15735,2^60⟩ ⟨dn3,true,#[#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634]],(-164),(-15826),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565],#[(-35565),(-26674),(-17782),(-8891),0,8891,17782,26674,35565]],(-104),34860,2^60⟩ ⟨dn4,true,#[#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897],#[(-41897),(-31423),(-20949),(-10474),0,10474,20949,31423,41897]],(-92),(-23235),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,74],#[19,29,39,59,69,79],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,10,10,10,10,10,3,10,10,10,10,10,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,9,10,10,10,10,10,10]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989]],(-80),(-4),2^60⟩ ⟨dn5,true,#[#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634]],(-80),(-4),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)],#[84310,63233,42155,21078,0,(-21078),(-42155),(-63233),(-84310)]],(-62),(-76122),2^60⟩ ⟨dn6,true,#[#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)],#[83564,62673,41782,20891,0,(-20891),(-41782),(-62673),(-83564)]],(-52),29083,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,76],#[69],#[10,10,10,10,10,10,0,10,10,10,10,10,10,1,10,10,10,10,10,10,2,10,10,10,10,10,10,3,10,10,10,10,10,10,4,10,10,10,10,10,10,5,10,10,10,10,10,10,6,10,10,10,10,10,10,7,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,10,10,9,10,10,10,10]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989],#[(-20989),(-15742),(-10495),(-5247),0,5247,10495,15742,20989]],(-86),15738,2^60⟩ ⟨dn7,true,#[#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634],#[(-31634),(-23725),(-15817),(-7908),0,7908,15817,23725,31634]],(-88),31629,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536],#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536],#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536],#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536],#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536],#[(-65536),(-49152),(-32768),(-16384),0,16384,32768,49152,65536]],(-62),114688,2^60⟩ ⟨dn8,true,#[#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)],#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)],#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)],#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)],#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)],#[64722,48542,32361,16181,0,(-16181),(-32361),(-48542),(-64722)]],(-46),16178,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566],#[(-41566),(-31175),(-20783),(-10392),0,10392,20783,31175,41566]],(-56),(-3),2^60⟩ ⟨dn9,true,#[#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922],#[(-30922),(-23191),(-15461),(-7730),0,7730,15461,23191,30922]],(-54),(-7734),2^60⟩
def dn10 : Donors := ⟨#[9,49],#[19,29,39,59,69,79],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-132006),(-145367),(-86437),(-36860),(-55513),(-91170),(-74786),52389],#[0,16384,63509,16384,122411,75710,110200,73604,57220]],(-16),(-58402),2^60⟩ ⟨dn10,true,#[#[0,(-131276),(-136613),(-79430),(-30363),(-53270),(-84412),(-63210),133525],#[0,21202,49954,21202,102591,73404,112495,84451,68067]],(-16),(-46826),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,(-1857596),(-1923015),(-1916175),(-1896187),(-1902496),(-1895656),(-1803936),103439],#[0,(-85949),(-62927),(-56087),(-42756),(-30006),(-35569),(-28729),41794],#[0,(-7307),(-467),42308,171519,40474,74065,49914,56753],#[0,66445,231584,36702,112739,50381,234650,122228,87082],#[0,(-192968),(-186129),(-138468),(-77648),(-113653),(-136045),(-135748),58875],#[0,156436,25648,410895,680203,498263,91719,64059,70899],#[0,(-193690),(-186851),(-125913),(-105634),(-96754),(-136794),(-136471),59871]],(-56),(-2203913),2^60⟩ ⟨dn11,true,#[#[0,(-1841240),(-1909375),(-1897563),(-1878683),(-1880454),(-1868731),(-1784706),229635],#[0,(-55206),(-43484),(-8660),(-10942),16161,1138,12860,121522],#[0,2008,13731,67360,170572,48831,91882,70075,129320],#[0,65442,205216,32966,78004,56344,235865,128695,91511],#[0,(-185425),(-173703),(-126378),(-70064),(-106131),(-122249),(-117359),154564],#[0,158439,23445,426168,675420,501305,108839,79789,91511],#[0,(-185984),(-174262),(-113847),(-98098),(-88789),(-122683),(-117918),153316]],(-56),(-2089140),2^60⟩
def dn12 : Donors := ⟨#[23],#[11,35,47,59,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-530898),(-219602),58926,304686,517678,697902,845358,960046]],(-22),1107502,2^60⟩ ⟨dn12,true,#[#[0,15143,162599,277287,359207,408359,424743,408359,359207]],(-12),424743,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,(-1780868),(-1828057),(-1799227),(-1788748),(-1784393),(-1792492),(-1725550),104869],#[0,(-14787),19335,43410,21568,91624,35478,50178,64879],#[0,(-46242),75317,56373,285174,108624,234277,18724,84674],#[0,77291,182888,36355,121797,50265,185239,153973,86621],#[0,(-169459),(-162505),(-94826),(-59013),(-69217),(-111449),(-112239),60212],#[0,203579,135388,506790,748738,588944,213326,71920,86621]],(-48),(-1864441),2^60⟩ ⟨dn13,true,#[#[0,(-1763722),(-1812457),(-1785041),(-1771422),(-1766947),(-1770559),(-1707533),233159],#[0,9211,45353,74320,49710,113748,68067,82396,148468],#[0,(-43919),44678,72643,261606,91201,236099,29267,120442],#[0,76101,143729,40499,87471,58856,194193,164689,99354],#[0,(-161734),(-149896),(-82478),(-51933),(-61558),(-97694),(-93667),153750],#[0,198329,117496,506667,734206,572084,216853,82396,96728]],(-48),(-1785251),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55],#[69],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-158690),(-127950),(-59907),(-22483),(-36250),(-76894),(-101470),68658],#[0,(-1887),22689,53429,242286,165018,112535,87959,79909],#[0,180017,55316,459704,733476,554787,159397,87959,124092],#[0,159322,66873,360875,598462,424620,89562,99516,124092]],(-38),100626,2^60⟩ ⟨dn14,true,#[#[0,(-148732),(-113109),(-46367),(-14882),(-24771),(-60907),(-80665),162902],#[0,(-19758),(-23287),24674,180471,113421,109675,89917,65341],#[0,135152,39861,449045,704955,531660,146921,85099,106238],#[0,145063,87246,286350,505691,367302,109675,119690,155313]],(-40),114108,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,31960,58916,99777,132545,158802,101835,68500,15426],#[0,97477,91037,194035,393261,265949,97933,135467,66657],#[0,66778,92738,182852,319444,221315,101268,102737,66657]],(-24),199201,2^60⟩ ⟨dn15,true,#[#[0,52707,84410,102163,129800,152288,100250,70804,86628],#[0,73521,48139,163599,316608,194376,93105,123561,50357],#[0,47155,45390,148148,253073,157420,87052,68903,50357]],(-24),180157,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-46116),(-123417),(-224008),(-191240),153367,(-139621),(-81538),(-31514)],#[0,37732,90055,34150,82887,78973,146019,97041,107354],#[0,37491,87683,37617,85830,84352,148234,95991,107354]],(-24),(-83886),2^60⟩ ⟨dn16,true,#[#[0,87677,215162,246978,304948,410799,495684,603398,737217],#[0,174518,333373,481781,660470,813920,977760,1138269,1293656],#[0,170988,328079,477455,654018,809593,973433,1133269,1295109]],(-38),2323503,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,(-1896252),(-2021855),(-2020108),(-1985493),(-2009613),(-2000343),(-1842818),103258],#[0,(-56044),(-44159),(-28112),(-6041),(-34532),(-18711),(-16965),69020],#[0,(-520785),(-445781),(-503219),(-478521),(-483160),(-427528),(-481707),63319],#[0,22094,89701,26837,74103,49342,98972,68212,56645]],(-32),(-2520527),2^60⟩ ⟨dn17,true,#[#[0,(-1877761),(-2009121),(-2005235),(-1966436),(-1988896),(-1978108),(-1822295),258148],#[0,(-71961),(-68076),(-44968),(-31344),(-44118),(-29650),(-27031),144945],#[0,(-516974),(-440283),(-504764),(-467425),(-488424),(-424190),(-476919),164283],#[0,18447,85721,24706,56634,41046,101029,66886,65006]],(-32),(-2513072),2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-24576),(-49224),(-61901),112230,43526,62972,144703,177479],#[0,143995,112559,391321,591850,473423,229361,185924,161276]],(-16),161276,2^60⟩ ⟨dn18,true,#[#[0,(-24576),(-90820),(-40347),100086,61056,87037,147141,161673],#[0,122813,67895,370628,542226,410869,185750,111613,87037]],(-14),111613,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,(-1683807),(-1726759),(-1697455),(-1687245),(-1683160),(-1692805),(-1629655),103692],#[0,(-4237),17817,20790,33954,43066,50340,43615,67908],#[0,(-328035),(-293411),(-319107),(-264660),(-294081),(-245628),(-285153),61023],#[0,(-6724),54263,9661,70696,27230,77650,43615,56780]],(-32),(-1968297),2^60⟩ ⟨dn19,true,#[#[0,(-1665797),(-1711467),(-1682540),(-1668476),(-1664923),(-1671181),(-1609767),251841],#[0,(-6258),20143,13886,40287,55687,60430,54173,134540],#[0,(-329686),(-291094),(-320164),(-254111),(-300021),(-240724),(-279878),157434],#[0,(-6258),20143,14302,40287,34029,79537,54172,80574]],(-32),(-1937174),2^60⟩
def dn20 : Donors := ⟨#[],#[19,39,59,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[],(-2),32768,2^60⟩ ⟨dn20,true,#[],0,0,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,44683,101031,167826,202042,233198,138762,68589,15426],#[0,153629,131018,353678,492183,380674,153276,66738,52609],#[0,94139,108208,201053,384860,280050,138762,140303,52609]],(-24),254651,2^60⟩ ⟨dn21,true,#[#[0,61178,119624,174524,199298,227787,147981,78991,91006],#[0,136617,96763,363184,493987,381902,158410,76180,74015],#[0,85547,88968,195886,335638,227058,147981,144972,74015]],(-24),273313,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,4253,26369,148693,192306,154596,71056,35737,61159],#[0,29873,92134,85647,128646,146111,137839,75851,(-7805)],#[0,145323,164241,289557,375395,295799,122730,69832,91948]],(-24),181848,2^60⟩ ⟨dn22,true,#[#[0,11172,52132,142983,176255,152214,91345,58622,95850],#[0,30325,97217,104270,128043,152995,147446,86349,37857],#[0,107711,121629,273137,362284,291183,132931,79312,96176]],(-24),211617,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,(-1689625),(-1760520),(-1770754),(-1718742),(-1757075),(-1738568),(-1636417),70147],#[0,(-707976),(-660739),(-670973),(-664444),(-650043),(-629181),(-657503),107421],#[0,(-402727),(-323320),(-369820),(-340453),(-344793),(-293834),(-359845),70269]],(-24),(-2791339),2^60⟩ ⟨dn23,true,#[#[0,(-1671537),(-1748522),(-1753869),(-1699273),(-1737089),(-1713700),(-1616978),286537],#[0,(-691117),(-647112),(-650481),(-647584),(-635342),(-611349),(-636149),252025],#[0,(-396811),(-318964),(-366942),(-327483),(-346798),(-290575),(-350634),176088]],(-24),(-2751615),2^60⟩
def dn24 : Donors := ⟨#[23],#[47,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,753664,1441792,2064384,2621440,3112960,3538944,3899392,4194304]],(-24),4718592,2^60⟩ ⟨dn24,true,#[#[0,163840,262144,294912,262144,163840,0,(-229376),(-524288)]],(-6),294912,2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-329184),(-247264),(-286950),(-234013),(-271048),(-211844),(-305254),57238],#[0,47714,91142,121853,172312,140287,118319,103548,63863],#[0,62772,13251,114453,223646,168665,53184,121938,69085]],(-24),(-170151),2^60⟩ ⟨dn25,true,#[#[0,(-337281),(-252816),(-290248),(-222996),(-289056),(-211840),(-302220),152519],#[0,67252,70893,128689,153320,141067,123615,127903,81829],#[0,64210,12379,119902,207255,161077,60651,137187,61843]],(-24),(-161153),2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,3032,85115,200691,239967,238747,148652,26770,37851],#[0,26852,120796,145620,209632,205853,178488,55400,(-7344)],#[0,208171,212649,475815,620489,505969,215504,34819,83971]],(-24),232623,2^60⟩ ⟨dn26,true,#[#[0,4594,91300,194759,227023,238068,160958,46926,65228],#[0,33301,124619,156364,209854,210110,184486,67432,30014],#[0,197806,192454,471255,608710,497324,219807,46926,96078]],(-24),257036,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,73858,117316,111558,166368,183008,132125,45638,(-25728)],#[0,168227,81299,404323,595441,441702,74824,(-42367),(-25728)],#[0,70941,115803,108981,166368,183008,125909,48439,(-25728)]],(-24),140640,2^60⟩ ⟨dn27,true,#[#[0,78293,133045,137089,184913,203772,162958,101421,94641],#[0,182784,89166,444881,641403,498868,145295,75781,94641],#[0,78154,134786,134959,184913,203772,163554,106844,94641]],(-24),279553,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,(-14178),(-45111),(-94263),(-118887),(-127817),(-99449),(-22470),26682],#[0,122567,126131,254316,338106,245744,71793,40860,26682]],(-16),26682,2^60⟩ ⟨dn28,true,#[#[0,5574,(-43578),(-90318),(-136543),(-139058),(-96869),(-21199),27953],#[0,116279,124822,233017,308048,223242,71531,22379,27953]],(-16),27953,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,(-1457603),(-1652280),(-1760631),(-1735721),(-1739438),(-1626061),(-1412173),(-22049)],#[0,(-554060),(-439352),(-312244),(-329711),(-290853),(-409342),(-515958),101696]],(-16),(-2065433),2^60⟩ ⟨dn29,true,#[#[0,(-1432348),(-1630507),(-1736595),(-1704325),(-1711015),(-1594664),(-1379937),383925],#[0,(-536102),(-419732),(-291593),(-311754),(-268842),(-382616),(-491460),350619]],(-16),(-2016079),2^60⟩
def dn30 : Donors := ⟨#[],#[29,59],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank30 : Tariff := .axes ⟨dn30,false,#[],0,0,2^60⟩ ⟨dn30,true,#[],0,0,2^60⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,(-1355677),(-1517433),(-1625756),(-1591412),(-1609534),(-1488878),(-1310046),(-18576)],#[0,(-479189),(-356261),(-235653),(-253738),(-217100),(-325235),(-441556),101366]],(-16),(-1845187),2^60⟩ ⟨dn31,true,#[#[0,(-1326674),(-1492972),(-1597248),(-1557458),(-1580513),(-1454929),(-1276018),368023],#[0,(-461676),(-336044),(-212905),(-236227),(-196478),(-298448),(-416067),335055]],(-16),(-1793726),2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-58655),(-91435),(-149416),(-41466),14084,(-16794),(-82027),(-146494)],#[0,(-58693),(-94659),(-158393),(-50207),5500,(-22198),(-81959),(-146494)]],(-16),(-146494),2^60⟩ ⟨dn32,true,#[#[0,(-63569),(-156711),(-315491),(-375620),(-555820),(-621356),(-777033),(-867790)],#[0,(-62108),(-154331),(-314040),(-373047),(-554369),(-619905),(-774635),(-866364)]],(-16),(-869860),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-84421),(-166341),(-400480),(-472845),(-278196),(-193066),(-28588),53332],#[0,181406,250368,482979,587440,516910,376216,137753,55833]],(-16),53332,2^60⟩ ⟨dn33,true,#[#[0,(-83314),(-165234),(-379154),(-483786),(-280021),(-194281),(-27481),57187],#[0,183728,252540,494950,596626,515538,356508,137753,55834]],(-16),54439,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-82812),(-152925),(-85415),(-76516),(-39226),(-104761),(-47525),29072],#[0,67254,145204,57237,105373,107511,184226,110199,35287]],(-16),18011,2^60⟩ ⟨dn34,true,#[#[0,(-86224),(-139226),(-69685),(-30326),(-30582),(-94748),(-21863),65353],#[0,74749,159398,74255,79639,117364,196537,133334,64362]],(-16),43673,2^60⟩
def dn35 : Donors := ⟨#[34],#[69],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,423883,1505227,2389963,3078091,3569611,3864523,3962827,3864523]],(-14),3962827,2^60⟩ ⟨dn35,true,#[#[0,482948,1760900,2842244,3726980,4415108,4906628,5201540,5299844]],(-16),5299844,2^60⟩
def dn36 : Donors := ⟨#[],#[35,71],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank36 : Tariff := .axes ⟨dn36,false,#[],0,0,2^60⟩ ⟨dn36,true,#[],2,49152,2^60⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,(-1074365),(-1194085),(-1188212),(-1226802),(-1169972),(-1159338),(-1019394),(-6108)],#[0,(-272427),(-132482),(-110135),(-65019),(-89977),(-97735),(-217455),100847]],(-16),(-1291821),2^60⟩ ⟨dn37,true,#[#[0,(-1043436),(-1168500),(-1159594),(-1195872),(-1139764),(-1127421),(-988464),329660],#[0,(-254255),(-115299),(-91877),(-46847),(-71086),(-74219),(-199283),288566]],(-16),(-1242720),2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-73728),(-146972),(-95743),(-106605),(-29457),(-106605),(-32877),31475],#[0,64352,148703,64352,149539,127218,185836,105203,31475]],(-16),31475,2^60⟩ ⟨dn38,true,#[#[0,(-73728),(-142930),(-69202),(-94394),(-21885),(-99381),(-18641),64740],#[0,80740,154468,80802,149480,124289,202179,128815,55087]],(-16),55086,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-106021),(-194517),(-490036),(-638384),(-442201),(-292258),(-57933),44909],#[0,274991,393992,672941,800599,698026,456412,146392,48088]],(-16),40371,2^60⟩ ⟨dn39,true,#[#[0,(-105999),(-197479),(-487140),(-653282),(-438499),(-291008),(-55284),48883],#[0,275620,390717,687078,812908,705865,455589,149019,50715]],(-16),43020,2^60⟩
def dn40 : Donors := ⟨#[],#[39,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank40 : Tariff := .axes ⟨dn40,false,#[],2,65536,2^60⟩ ⟨dn40,true,#[],0,0,2^60⟩
def chart : Sheet := ⟨frame,1024,#[14986161,15641521,15888742,16543538,16093542,18115245,16134502,18081770,17546009,18526427,12420946,18452480,12679612,18523247,20062118,20427312,12085377,22800766,12880288,23674880,20000543,18966549,12639479,32173491,17576409,19599015,20358797,22859337,12573280,46268416,12922909,22454850,20098593,18480446,30032632,37580800,13956723,19264829,20706726,36966400,14986161,27469580,14986161,21639567,23920060,16124776,14986161,37785600,16134502,22783475,16939680,22256249,14986161,27474586,18321879,26381894,17648514,16245883,14986161,58851328,14986161,16543776,23797050,22451975,18475691,28421620,14986161,21322764,17281284,36966400,14986161,56492032,14986161,17382246,24478237,22154579,18427094,30041506,14986161,52559872,20358797],#[0,0,0,(-3374417),(-4311191),(-3281365),153202,6818008,0,0,(-2247733),(-7271788),(-9821811),(-10586768),(-9805682),(-7187953),(-2076382),0,37576,(-7279333),(-11305010),(-13142344),(-13659057),(-13126527),(-11264723),(-7163815),276311,(-3394054),(-9827345),(-13145005),(-14322609),(-14654385),(-14322609),(-13113372),(-9750300),(-3180891),(-4329735),(-10586768),(-13659057),(-14654385),(-14986161),(-14654385),(-13659057),(-10531796),(-4109984),(-3302129),(-9806415),(-13134511),(-14322609),(-14654385),(-14322609),(-13099692),(-9714778),0,128017,(-7207287),(-11271056),(-13121355),(-13659057),(-13104576),(-11229159),(-7091770),0,6772864,(-2103196),(-7183085),(-9767277),(-10531796),(-9731316),(-7099249),(-1693779),6912525,0,0,432439,(-3211356),(-4211808),(-3130959),372901,6910046,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=1224069537 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 123 118 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 4407760 6643056 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 7468608 8798440 51 45 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 4407760 6643056 40 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-17705184) (-17548440) 32 27 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 4407760 6643056 43 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 13762560 (-13591704) 30 23 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 8728944 6493536 28 27 (by decide +kernel)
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
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9
end
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9
open Finset PublicNineGrid
theorem bound : ∀ q : Fin 81 ≃ Fin 9 × Fin 9, q 59 = (0,0) → q 71 = (0,8) → q 79 = (8,0) →
   let w := q.trans finProdFinEquiv
   w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 9 → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) ≤ 298845 := by
 intro q a b c
 let w := q.trans finProdFinEquiv
 change w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 9 → _
 intro h35 h39 h47 h19 h29 h11 h69
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have he : chart.frame.holds w := by
  intro i hi
  change i ∈ ({59,71,79,35,39,47,19,29,11,69} : Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ra
  · exact rb
  · exact rc
  · exact h35
  · exact h39
  · exact h47
  · exact h19
  · exact h29
  · exact h11
  · exact h69
 have cap := PublicNineGrid.originalBound chart freeChairs 298845 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) w he (fun i => by
   have rest : ∀ u v : Fin 81, chart.extra u v = true := by decide +kernel
   exact rest i (w i))
 have same := DelacorteNinePhysical.scorePaysTheRealSalary w
 have real : DelacorteNinePhysical.physical w = OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := DelacorteNinePhysical.unflatten q
 rw [← real]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9

-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
/- For each divisor of the labels, expand squared pair distances around the
centre of the grid. Pay a label price and a cell price to cover each radial
term and its two coordinate charges. A one-dimensional table then bounds
the squared sum of the coordinates plus these charges from below, separately
on each axis. The sum of the label and cell prices minus the guaranteed lower
bounds gives 1224109478/4096 as an upper bound on the original integer score.
An LP search produced the individual prices. Lean checks the inequalities
on the displayed integers independently of the search. -/
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79,35,39,47,19,29,11,69},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194744876100765702029052
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,73,75,77],#[11,19,29,35,39,47,59,69,71,79],#[30,0,30,1,30,2,30,3,30,4,30,30,30,5,30,6,30,7,30,30,30,8,30,9,30,10,30,11,30,30,30,12,30,13,30,30,30,14,30,30,30,15,30,16,30,17,30,30,30,18,30,19,30,20,30,21,30,22,30,30,30,23,30,24,30,25,30,26,30,30,30,30,30,27,30,28,30,29,30,30,30]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-234),0,2^60⟩ ⟨dn2,true,#[#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147],#[(-5147),(-3860),(-2574),(-1287),0,1287,2574,3860,5147]],(-236),(-2586),2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055]],(-174),1534,2^60⟩ ⟨dn3,true,#[#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836]],(-164),(-7918),2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)],#[8817,6613,4409,2204,0,(-2204),(-4409),(-6613),(-8817)]],(-104),(-8822),2^60⟩ ⟨dn4,true,#[#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261],#[(-28261),(-21196),(-14131),(-7065),0,7065,14131,21196,28261]],(-92),(-14135),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,74],#[19,29,39,59,69,79],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,10,10,10,10,10,3,10,10,10,10,10,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,9,10,10,10,10,10,10]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055]],(-68),(-3086),2^60⟩ ⟨dn5,true,#[#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836]],(-80),0,2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)],#[3025,2269,1512,756,0,(-756),(-1512),(-2269),(-3025)]],(-62),(-2272),2^60⟩ ⟨dn6,true,#[#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)],#[24077,18058,12038,6019,0,(-6019),(-12038),(-18058),(-24077)]],(-52),12035,2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,76],#[69],#[10,10,10,10,10,10,0,10,10,10,10,10,10,1,10,10,10,10,10,10,2,10,10,10,10,10,10,3,10,10,10,10,10,10,4,10,10,10,10,10,10,5,10,10,10,10,10,10,6,10,10,10,10,10,10,7,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,10,10,9,10,10,10,10]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055],#[(-2055),(-1541),(-1027),(-514),0,514,1027,1541,2055]],(-74),(-1545),2^60⟩ ⟨dn7,true,#[#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836],#[(-15836),(-11877),(-7918),(-3959),0,3959,7918,11877,15836]],(-88),15836,2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705],#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705],#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705],#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705],#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705],#[(-58705),(-44029),(-29353),(-14676),0,14676,29353,44029,58705]],(-62),102732,2^60⟩ ⟨dn8,true,#[#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)],#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)],#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)],#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)],#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)],#[57959,43469,28979,14490,0,(-14490),(-28979),(-43469),(-57959)]],(-46),14487,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130],#[(-15130),(-11347),(-7565),(-3782),0,3782,7565,11347,15130]],(-56),(-3),2^60⟩ ⟨dn9,true,#[#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074],#[(-15074),(-11306),(-7537),(-3769),0,3769,7537,11306,15074]],(-54),(-3772),2^60⟩
def dn10 : Donors := ⟨#[9,49],#[19,29,39,59,69,79],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-170705),(-179804),(-174896),(-189380),(-234917),(-328138),(-461365),(-335072)],#[0,(-9099),(-22597),(-74635),(-120366),(-257768),(-338720),(-524035),(-669097)]],(-4),(-179804),2^60⟩ ⟨dn10,true,#[#[0,(-180521),(-176509),(-120482),(-101107),(-105780),(-125612),(-109263),141796],#[0,16384,40088,19235,103672,67246,110821,136312,71258]],(-16),(-92879),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,(-1882328),(-1954300),(-1958585),(-1948820),(-1959287),(-1956753),(-1875577),(-9686)],#[0,(-68007),(-70947),(-56301),(-61800),(-58670),(-82702),(-85642),(-23263)],#[0,(-2940),(-5879),16624,145186,16504,(-9458),(-20575),17002],#[0,73623,156393,(-8819),33625,(-14696),186196,26145,(-23514)],#[0,(-177068),(-180007),(-182945),(-108583),(-181207),(-191763),(-194703),(-14819)],#[0,(-2939),20575,408591,621999,423504,10966,(-20574),(-23514)],#[0,(-179946),(-182886),(-162876),(-137237),(-161499),(-194642),(-197581),(-15070)]],(-56),(-2448271),2^60⟩ ⟨dn11,true,#[#[0,(-1830666),(-1911471),(-1902775),(-1888703),(-1893670),(-1883298),(-1802798),222140],#[0,(-74125),(-62667),(-21519),(-20101),(-2594),(-6604),4853,174664],#[0,(-23225),(-6476),44103,148176,32840,103148,55754,112784],#[0,76199,203187,44607,74268,67521,265705,145338,112127],#[0,(-175881),(-164424),(-119814),(-64077),(-110514),(-108360),(-96903),179916],#[0,400177,22915,438591,653150,493281,119088,90435,101893],#[0,(-175546),(-164089),(-106107),(-92024),(-88830),(-108025),(-96568),178289]],(-56),(-2095141),2^60⟩
def dn12 : Donors := ⟨#[23],#[11,35,47,59,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-564131),(-252835),25693,271453,484445,664669,812125,926813]],(-22),1074269,2^60⟩ ⟨dn12,true,#[#[0,(-214311),(-66855),47833,129753,178905,195289,178905,129753]],(-12),195289,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,(-1804239),(-1857083),(-1844993),(-1843838),(-1847065),(-1865901),(-1797131),(-7665)],#[0,(-15250),(-21694),11295,(-21694),33188,(-30512),(-34920),(-39329)],#[0,(-44755),23085,15052,250298,79449,90586,(-62390),23916],#[0,88319,87244,(-13226),35121,(-13226),129736,40315,(-26453)],#[0,(-159547),(-161017),(-141421),(-99408),(-139855),(-172773),(-177182),(-14900)],#[0,(-4409),121490,488296,693848,523593,138583,(-22044),(-20574)]],(-48),(-2135985),2^60⟩ ⟨dn13,true,#[#[0,(-1755103),(-1817635),(-1789091),(-1785876),(-1778185),(-1784227),(-1726784),225337],#[0,12927,42512,96496,47246,115662,62480,84225,170030],#[0,(-27800),44711,87363,276648,112907,265823,43498,125102],#[0,78253,144189,50817,88547,66051,211641,166753,100370],#[0,(-157562),(-144635),(-80290),(-54522),(-68938),(-88571),(-78583),178163],#[0,492636,125793,517796,718476,564458,219762,84225,100370]],(-48),(-1772067),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55],#[69],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-155298),(-133663),(-112024),(-79411),(-113440),(-145419),(-172933),(-25410)],#[0,28067,(-18207),3431,154953,32084,(-17635),(-42211),(-69726)],#[0,21638,43274,412598,650681,480428,80553,(-42211),(-60337)],#[0,104767,43273,301853,501551,313059,(-17635),(-28959),(-60337)]],(-26),(-190569),2^60⟩ ⟨dn14,true,#[#[0,(-155577),(-120831),(-57943),(-30004),(-45338),(-69914),(-84318),175318],#[0,(-1173),(-3879),51786,197701,106839,106361,91956,67380],#[0,314726,62358,477914,696277,522296,138514,81785,102485],#[0,170323,64963,298568,512013,361789,106361,101475,161473]],(-40),103826,2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,38573,69530,61196,93963,116399,56403,22164,(-18662)],#[0,119132,26505,125219,324679,204339,54933,34255,(-9247)],#[0,121258,15472,81675,206939,88267,(-31617),(-64386),(-70649)]],(-24),23314,2^60⟩ ⟨dn15,true,#[#[0,55377,90224,141338,123780,184018,136638,110958,150780],#[0,82758,39608,200105,357093,240411,136638,163067,149495],#[0,50120,111931,158928,286180,199017,136638,116727,149495]],(-24),273275,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-48212),(-124538),(-239715),(-209541),111525,(-170357),(-113380),(-72965)],#[0,36021,63508,32976,91318,56966,140680,66253,90641],#[0,36064,61719,34547,92528,58774,140492,65398,90641]],(-24),(-118900),2^60⟩ ⟨dn16,true,#[#[0,82786,204041,241286,285133,386259,477306,581842,713857],#[0,170430,325689,476951,652008,800365,964205,1120090,1273045],#[0,167629,321050,472315,644964,795728,959568,1115455,1273268]],(-38),2281448,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,(-1923683),(-2063673),(-2062853),(-2033735),(-2061825),(-2061618),(-1916261),(-8750)],#[0,(-72034),(-64891),(-71007),(-44846),(-69979),(-67964),(-68952),(-3728)],#[0,(-530012),(-460791),(-528984),(-501017),(-526822),(-465338),(-526929),(-11693)],#[0,28136,69957,1234,32261,2262,73352,7175,4110]],(-32),(-2659555),2^60⟩ ⟨dn17,true,#[#[0,(-1874680),(-2013052),(-2008786),(-1977368),(-2000868),(-1997551),(-1848129),244669],#[0,(-57991),(-53982),(-35614),(-29357),(-45656),(-34953),(-37179),138205],#[0,(-496685),(-430401),(-492289),(-457587),(-484371),(-416399),(-478532),180112],#[0,8035,76605,10050,37030,20052,84374,40048,29097]],(-32),(-2528763),2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-2338),(-97451),(-87769),13406,(-80289),(-70494),(-58541),(-25154)],#[0,24576,59752,308373,477462,351649,89185,38910,(-33965)]],(-16),(-33965),2^60⟩ ⟨dn18,true,#[#[0,(-25246),(-76227),(-52819),59178,19864,62291,90138,102254],#[0,245015,82993,372771,519670,385074,150234,87537,62291]],(-14),86867,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,(-1710999),(-1759339),(-1736819),(-1733056),(-1736388),(-1757284),(-1702631),(-7484)],#[0,(-20459),1027,7230,2960,4026,3082,2315,5187],#[0,(-333623),(-296256),(-332596),(-277906),(-330422),(-304866),(-330541),(-10597)],#[0,2397,22546,260,30894,14999,67546,2315,23802]],(-32),(-2087565),2^60⟩ ⟨dn19,true,#[#[0,(-1662096),(-1711701),(-1682774),(-1677031),(-1674966),(-1689166),(-1636651),238135],#[0,(-19049),5353,23403,13271,40155,19110,9326,60597],#[0,(-302102),(-270395),(-297063),(-237053),(-289145),(-220438),(-283306),173100],#[0,(-10870),4753,(-5031),12671,2887,49465,8726,33128]],(-32),(-1986768),2^60⟩
def dn20 : Donors := ⟨#[],#[19,39,59,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[],(-2),32768,2^60⟩ ⟨dn20,true,#[],0,0,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,49747,118425,177387,190856,218373,120384,29029,(-18662)],#[0,76119,125271,328331,472524,390720,157146,29029,7710],#[0,143620,91957,177077,357289,246670,120384,63342,7709]],(-24),198565,2^60⟩ ⟨dn21,true,#[#[0,66462,143921,230934,220673,280855,202089,120360,130906],#[0,268988,155422,411020,528372,427515,210821,118927,149495],#[0,94765,105060,231466,374987,271798,202089,176856,149495]],(-24),370168,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,877,34746,86835,110918,92228,36800,3959,13042],#[0,44240,102488,105306,115677,114595,119456,48028,30706],#[0,12143,60414,222815,308885,239439,88271,40794,12371]],(-24),118554,2^60⟩ ⟨dn22,true,#[#[0,(-17606),18421,93553,123011,90138,29111,(-1572),25037],#[0,(-2049),60522,63733,90288,86952,90000,22340,(-35571)],#[0,161961,102531,242771,311547,237880,70581,15309,39254]],(-24),85380,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,(-1720006),(-1802026),(-1815955),(-1769611),(-1814927),(-1799269),(-1712794),(-42820)],#[0,(-735848),(-697881),(-710632),(-717805),(-710676),(-695826),(-730243),(-3338)],#[0,(-415534),(-339447),(-393555),(-364100),(-391171),(-340759),(-412452),(-6586)]],(-24),(-2926288),2^60⟩ ⟨dn23,true,#[#[0,(-1671091),(-1752587),(-1763772),(-1713233),(-1755854),(-1737325),(-1646268),269867],#[0,(-695199),(-654181),(-665366),(-669294),(-656528),(-639059),(-672561),226303],#[0,(-385382),(-310932),(-358870),(-324877),(-350952),(-293283),(-366065),179560]],(-24),(-2784018),2^60⟩
def dn24 : Donors := ⟨#[23],#[47,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,753664,1441792,2064384,2621440,3112960,3538944,3899392,4194304]],(-24),4718592,2^60⟩ ⟨dn24,true,#[#[0,163840,262144,294912,262144,163840,0,(-229376),(-524288)]],(-6),294912,2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-360879),(-272052),(-291553),(-233992),(-289169),(-234239),(-307954),32350],#[0,57561,89041,164361,303712,335789,416983,384245,498573],#[0,134167,147195,255445,373929,344052,237841,292771,237595]],(-24),3602,2^60⟩ ⟨dn25,true,#[#[0,(-327082),(-253967),(-300152),(-230848),(-292234),(-206757),(-304851),162258],#[0,69304,41250,98201,124194,104151,85125,151124,30148],#[0,69304,56117,122008,188231,124515,22231,91534,30148]],(-24),(-200700),2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,30937,144901,210665,227844,228721,144018,36316,30505],#[0,56676,165396,197193,233856,200959,176759,57569,33645],#[0,9576,173805,454832,594258,487489,215661,44105,9431]],(-24),237274,2^60⟩ ⟨dn26,true,#[#[0,(-13911),71843,191574,209519,212225,127103,9803,16303],#[0,22801,112800,145356,193725,176255,153270,29809,(-23461)],#[0,363321,194798,465390,583564,468974,188355,9803,54613]],(-24),186058,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,53681,112264,103612,128325,143605,96488,3122,(-44812)],#[0,24713,78564,401607,580206,440692,82425,(-60092),(-44812)],#[0,60969,106812,103612,128325,143605,88116,12116,(-44812)]],(-24),83513,2^60⟩ ⟨dn27,true,#[#[0,80173,149316,164496,171979,233804,200348,128136,131134],#[0,302004,88144,448447,623325,490874,152851,69309,131134],#[0,84175,142645,160355,171979,233804,192739,135856,131134]],(-24),303113,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,51187,66844,17692,34530,85191,123477,80288,129440],#[0,71418,5963,169148,281415,222316,62596,88641,129440]],(-16),129440,2^60⟩ ⟨dn28,true,#[#[0,53724,54143,11051,(-23083),(-5256),38436,30743,79895],#[0,96101,41459,172504,255260,173943,25752,30743,83730]],(-16),79895,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,(-1487277),(-1688941),(-1802267),(-1787574),(-1800760),(-1686886),(-1481298),(-124453)],#[0,(-583282),(-468594),(-342503),(-367906),(-341370),(-466539),(-578437),5379]],(-16),(-2155480),2^60⟩ ⟨dn29,true,#[#[0,(-1429816),(-1631229),(-1744473),(-1719439),(-1731559),(-1616178),(-1407196),368304],#[0,(-540963),(-425582),(-299387),(-323013),(-286435),(-409457),(-524770),325203]],(-16),(-2042453),2^60⟩
def dn30 : Donors := ⟨#[],#[29,59],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank30 : Tariff := .axes ⟨dn30,false,#[],0,0,2^60⟩ ⟨dn30,true,#[],0,0,2^60⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,(-1385447),(-1552775),(-1670527),(-1643380),(-1671012),(-1550720),(-1379713),(-121160)],#[0,(-506798),(-383918),(-263626),(-291258),(-264111),(-381863),(-503404),5447]],(-16),(-1934638),2^60⟩ ⟨dn31,true,#[#[0,(-1323528),(-1493870),(-1610352),(-1571755),(-1600258),(-1476521),(-1302320),352912],#[0,(-466529),(-342792),(-219912),(-248416),(-208492),(-325835),(-449180),309023]],(-16),(-1820171),2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,2785,(-61440),(-167197),(-76678),(-30282),(-67845),(-201559),(-200860)],#[0,3808,(-60918),(-170271),(-79421),(-33284),(-69603),(-200693),(-200860)]],(-16),(-200860),2^60⟩ ⟨dn32,true,#[#[0,(-63116),(-170148),(-324675),(-385547),(-572975),(-638511),(-791140),(-893781)],#[0,(-62728),(-166647),(-321164),(-381048),(-569464),(-635000),(-787649),(-893560)]],(-16),(-894139),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-81920),(-191234),(-423235),(-545080),(-392803),(-200321),(-119294),(-34980)],#[0,81920,276716,470817,565718,477787,307133,71940,(-37374)]],(-16),(-37374),2^60⟩ ⟨dn33,true,#[#[0,(-86565),(-168023),(-389104),(-508610),(-316167),(-227308),(-52952),31517],#[0,216688,263214,495942,592371,508160,341135,115532,33612]],(-16),28967,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-83711),(-148757),(-91367),(-84243),(-88982),(-154078),(-80629),(-5979)],#[0,80852,158114,73889,76061,76274,156274,70279,3082]],(-16),(-15093),2^60⟩ ⟨dn34,true,#[#[0,(-81771),(-146624),(-77139),(-48488),(-46380),(-100300),(-34991),53321],#[0,67512,152915,76925,84248,112178,194071,118612,47129]],(-16),30545,2^60⟩
def dn35 : Donors := ⟨#[34],#[69],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-16150),(-114454),(-409366),(-900886),(-1589014),(-2473750),(-3555094),(-4833046)]],(-2),(-16150),2^60⟩ ⟨dn35,true,#[#[0,475506,1753458,2834802,3719538,4407666,4899186,5194098,5292402]],(-16),5292402,2^60⟩
def dn36 : Donors := ⟨#[],#[35,71],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank36 : Tariff := .axes ⟨dn36,false,#[],0,0,2^60⟩ ⟨dn36,true,#[],2,49152,2^60⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,(-1101587),(-1228841),(-1233145),(-1283082),(-1232696),(-1231243),(-1093246),(-110573)],#[0,(-297264),(-158108),(-144479),(-107427),(-143946),(-161669),(-288923),6861]],(-16),(-1390510),2^60⟩ ⟨dn37,true,#[#[0,(-1044625),(-1181191),(-1175188),(-1219687),(-1164511),(-1155633),(-1022096),309491],#[0,(-256860),(-124582),(-104411),(-61710),(-92905),(-100206),(-236772),262926]],(-16),(-1281397),2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-53010),(-126738),(-70384),(-138217),(-63429),(-138495),(-90338),(-16147)],#[0,74388,122649,48157,124988,57273,123404,36401,(-16610)]],(-16),(-16610),2^60⟩ ⟨dn38,true,#[#[0,(-74172),(-134259),(-53189),(-96043),(-13599),(-81263),(-7535),72190],#[0,73217,146945,87997,161725,126212,206212,139853,66125]],(-16),65681,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-103781),(-196038),(-490433),(-673831),(-507796),(-226488),(-141154),(-36876)],#[0,98304,386457,637235,751818,641302,375992,60930,(-37374)]],(-16),(-42851),2^60⟩ ⟨dn39,true,#[#[0,(-103981),(-196674),(-485209),(-661606),(-455993),(-316872),(-62688),40526],#[0,353896,401528,691777,809428,701835,446861,139597,41293]],(-16),35616,2^60⟩
def dn40 : Donors := ⟨#[],#[39,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank40 : Tariff := .axes ⟨dn40,false,#[],2,65536,2^60⟩ ⟨dn40,true,#[],0,0,2^60⟩
def chart : Sheet := ⟨frame,1024,#[15092857,15748217,15986507,16642518,16191307,18136668,16232267,18165474,17635562,18499593,12463348,18452480,12717950,18570678,20150669,20484724,12123834,22766025,12921628,23674880,20116490,18957882,12672157,32120022,17675237,19634021,20447937,23051927,12604036,46268416,12953422,22483915,20081432,18521115,26230492,37580800,13982637,19292867,20733044,36966400,15092857,27495955,15092857,21648609,23999556,16152145,15092857,37785600,16232267,22765667,17018364,22293498,15092857,27438443,18401394,26355158,17737659,16282351,15092857,58851328,15092857,16580889,23901168,22482789,18545199,28325899,15092857,21348717,17348181,36966400,15092857,56492032,15092857,17419496,24649877,22180291,18505346,29976646,15092857,52559872,20447937],#[0,0,0,(-3365852),(-4367894),(-3303014),143777,6812430,0,6687447,(-2226139),(-7304024),(-9895125),(-10663718),(-9879289),(-7232123),(-1936320),0,(-26856),(-7321866),(-11379164),(-13226693),(-13765753),(-13218775),(-11345756),(-7219133),216132,(-3409372),(-9901144),(-13230139),(-14429305),(-14761081),(-14429305),(-13212751),(-9863477),(-3266000),(-4425274),(-10670152),(-13765753),(-14761081),(-15092857),(-14761081),(-13763179),(-10645083),(-4210783),(-3410369),(-9901629),(-13229111),(-14429305),(-14761081),(-14429305),(-13213275),(-9860065),0,20811,(-7331567),(-11377109),(-13224638),(-13765753),(-13216720),(-11354573),(-7228834),0,0,(-2278065),(-7318576),(-9888960),(-10655377),(-9873124),(-7246676),(-2141720),6855601,0,0,213376,(-3376294),(-4378336),(-3313456),189965,6761972,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=1224109478 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 1080912 117 118 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 431480 3325560 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ (-1851640) 5934880 52 46 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 431480 3325560 34 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ (-635208) (-5056128) 31 26 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 431480 3325560 37 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 12328120 (-12171320) 31 23 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 3177216 3165624 28 27 (by decide +kernel)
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
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63
end
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63
open Finset PublicNineGrid
theorem bound : ∀ q : Fin 81 ≃ Fin 9 × Fin 9, q 59 = (0,0) → q 71 = (0,8) → q 79 = (8,0) →
   let w := q.trans finProdFinEquiv
   w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 63 → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) ≤ 298854 := by
 intro q a b c
 let w := q.trans finProdFinEquiv
 change w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 = 63 → _
 intro h35 h39 h47 h19 h29 h11 h69
 have ra:w 59=0:=by change finProdFinEquiv (q 59)=0;rw [a];decide
 have rb:w 71=8:=by change finProdFinEquiv (q 71)=8;rw [b];decide
 have rc:w 79=72:=by change finProdFinEquiv (q 79)=72;rw [c];decide
 have he : chart.frame.holds w := by
  intro i hi
  change i ∈ ({59,71,79,35,39,47,19,29,11,69} : Finset (Fin 81)) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ra
  · exact rb
  · exact rc
  · exact h35
  · exact h39
  · exact h47
  · exact h19
  · exact h29
  · exact h11
  · exact h69
 have cap := PublicNineGrid.originalBound chart freeChairs 298854 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) w he (fun i => by
   have rest : ∀ u v : Fin 81, chart.extra u v = true := by decide +kernel
   exact rest i (w i))
 have same := DelacorteNinePhysical.scorePaysTheRealSalary w
 have real : DelacorteNinePhysical.physical w = OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := DelacorteNinePhysical.unflatten q
 rw [← real]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63

-- Credit: @Aranduil
-- Source: https://oeis.org/A261177
/- For each divisor of the labels, expand squared pair distances around the
centre of the grid. Pay a label price and a cell price to cover each radial
term and its two coordinate charges. A one-dimensional table then bounds
the squared sum of the coordinates plus these charges from below, separately
on each axis. The sum of the label and cell prices minus the guaranteed lower
bounds gives 1224051652/4096 as an upper bound on the original integer score.
An LP search produced the individual prices. Lean checks the inequalities
on the displayed integers independently of the search. -/
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63
open Finset PublicNineGrid
def frame : Frame := ⟨{59,71,79,35,39,47,19,29,11},#[0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,73,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,72,0]⟩
def freeChairs : ℕ := 1194754099472802556804860
def dn2 : Donors := ⟨#[1,3,5,7,9,13,15,17,21,23,25,27,31,33,37,41,43,45,49,51,53,55,57,61,63,65,67,69,73,75,77],#[11,19,29,35,39,47,59,71,79],#[31,0,31,1,31,2,31,3,31,4,31,31,31,5,31,6,31,7,31,31,31,8,31,9,31,10,31,11,31,31,31,12,31,13,31,31,31,14,31,31,31,15,31,16,31,17,31,31,31,18,31,19,31,20,31,21,31,22,31,31,31,23,31,24,31,25,31,26,31,27,31,31,31,28,31,29,31,30,31,31,31]⟩
def bank2 : Tariff := .axes ⟨dn2,false,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-248),0,2^60⟩ ⟨dn2,true,#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0]],(-236),0,2^60⟩
def dn3 : Donors := ⟨#[2,5,8,14,17,20,23,26,32,38,41,44,50,53,56,62,65,68,74,77,80],#[11,29,35,47,59,71],#[21,21,0,21,21,1,21,21,2,21,21,21,21,21,3,21,21,4,21,21,5,21,21,6,21,21,7,21,21,21,21,21,8,21,21,21,21,21,9,21,21,10,21,21,11,21,21,21,21,21,12,21,21,13,21,21,14,21,21,21,21,21,15,21,21,16,21,21,17,21,21,21,21,21,18,21,21,19,21,21,20]⟩
def bank3 : Tariff := .axes ⟨dn3,false,#[#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162],#[(-3162),(-2371),(-1581),(-790),0,790,1581,2371,3162]],(-174),2362,2^60⟩ ⟨dn3,true,#[#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)],#[316,237,158,79,0,(-79),(-158),(-237),(-316)]],(-164),158,2^60⟩
def dn4 : Donors := ⟨#[3,7,15,23,27,31,43,51,55,63,67,75],#[11,19,35,39,47,59,71,79],#[12,12,12,0,12,12,12,1,12,12,12,12,12,12,12,2,12,12,12,12,12,12,12,3,12,12,12,4,12,12,12,5,12,12,12,12,12,12,12,12,12,12,12,6,12,12,12,12,12,12,12,7,12,12,12,8,12,12,12,12,12,12,12,9,12,12,12,10,12,12,12,12,12,12,12,11,12,12,12,12,12]⟩
def bank4 : Tariff := .axes ⟨dn4,false,#[#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478]],(-104),3472,2^60⟩ ⟨dn4,true,#[#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066]],(-92),(-5538),2^60⟩
def dn5 : Donors := ⟨#[4,9,14,24,34,44,49,54,64,69,74],#[19,29,39,59,79],#[11,11,11,11,0,11,11,11,11,1,11,11,11,11,2,11,11,11,11,11,11,11,11,11,3,11,11,11,11,11,11,11,11,11,4,11,11,11,11,11,11,11,11,11,5,11,11,11,11,6,11,11,11,11,7,11,11,11,11,11,11,11,11,11,8,11,11,11,11,9,11,11,11,11,10,11,11,11,11,11,11]⟩
def bank5 : Tariff := .axes ⟨dn5,false,#[#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478]],(-82),(-2613),2^60⟩ ⟨dn5,true,#[#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066]],(-80),(-11070),2^60⟩
def dn6 : Donors := ⟨#[5,17,23,41,53,65,77],#[11,29,35,47,59,71],#[7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6,7,7,7]⟩
def bank6 : Tariff := .axes ⟨dn6,false,#[#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478]],(-62),2605,2^60⟩ ⟨dn6,true,#[#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066]],(-52),(-5536),2^60⟩
def dn7 : Donors := ⟨#[6,13,20,27,34,41,48,55,62,69,76],#[],#[11,11,11,11,11,11,0,11,11,11,11,11,11,1,11,11,11,11,11,11,2,11,11,11,11,11,11,3,11,11,11,11,11,11,4,11,11,11,11,11,11,5,11,11,11,11,11,11,6,11,11,11,11,11,11,7,11,11,11,11,11,11,8,11,11,11,11,11,11,9,11,11,11,11,11,11,10,11,11,11,11]⟩
def bank7 : Tariff := .axes ⟨dn7,false,#[#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478],#[(-3478),(-2608),(-1739),(-869),0,869,1739,2608,3478]],(-88),(-5),2^60⟩ ⟨dn7,true,#[#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066]],(-88),(-5),2^60⟩
def dn8 : Donors := ⟨#[7,15,23,31,55,63],#[39,47,71,79],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]⟩
def bank8 : Tariff := .axes ⟨dn8,false,#[#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515],#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515],#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515],#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515],#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515],#[(-40515),(-30387),(-20258),(-10129),0,10129,20258,30387,40515]],(-62),70899,2^60⟩ ⟨dn8,true,#[#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)],#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)],#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)],#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)],#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)],#[37986,28490,18993,9497,0,(-9497),(-18993),(-28490),(-37986)]],(-46),9494,2^60⟩
def dn9 : Donors := ⟨#[8,17,26,44,53,62,80],#[35,71],#[7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def bank9 : Tariff := .axes ⟨dn9,false,#[#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588],#[(-7588),(-5691),(-3794),(-1897),0,1897,3794,5691,7588]],(-56),0,2^60⟩ ⟨dn9,true,#[#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066],#[(-11066),(-8299),(-5533),(-2766),0,2766,5533,8299,11066]],(-54),(-2770),2^60⟩
def dn10 : Donors := ⟨#[9,49,69],#[19,29,39,59,79],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10 : Tariff := .axes ⟨dn10,false,#[#[0,(-149096),(-211698),(-166176),(-158676),(-168530),(-219872),(-199075),(-17391)],#[0,(-49152),(-110111),(-173082),(-98599),(-193645),(-172553),(-181257),(-159563)],#[0,168698,12388,359203,494099,319297,(-43280),(-136313),(-197641)]],(-18),(-392955),2^60⟩ ⟨dn10,true,#[#[0,(-151637),(-200789),(-165478),(-154375),(-171314),(-212929),(-200979),28801],#[0,(-49152),(-95334),(-155258),(-75626),(-153960),(-120703),(-141342),(-135570)],#[0,164698,(-12139),337257,465832,284632,(-52881),(-167397),(-216549)]],(-16),(-351803),2^60⟩
def dn11 : Donors := ⟨#[10,21,32,43,54,65,76],#[],#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7]⟩
def bank11 : Tariff := .axes ⟨dn11,false,#[#[0,(-1863937),(-1938774),(-1937904),(-1927554),(-1936166),(-1935296),(-1853099),35709],#[0,(-79651),(-78782),(-46256),(-63285),(-45904),(-75305),(-74435),10628],#[0,(-14058),(-13189),(-712),139716,27027,13693,(-8842),46458],#[0,101113,177393,2608,54014,4347,183202,52364,6955],#[0,(-171150),(-170281),(-145171),(-90535),(-143555),(-166803),(-165934),29883],#[0,869,35649,410603,645206,474729,51367,6085,6955],#[0,(-171856),(-170987),(-127336),(-113152),(-124769),(-167510),(-166641),29322]],(-56),(-2356366),2^60⟩ ⟨dn11,true,#[#[0,(-1849966),(-1928442),(-1925675),(-1912846),(-1920142),(-1917376),(-1837939),114864],#[0,(-75531),(-65014),(-38101),(-58978),(-39259),(-67367),(-64601),66346],#[0,(-13415),1230,9815,139836,11111,105537,3183,45892],#[0,88059,193264,11838,53530,13832,220068,74763,34319],#[0,(-167715),(-164949),(-129436),(-84567),(-128911),(-153884),(-151117),79720],#[0,446870,27108,417365,636096,441804,69555,19364,25849],#[0,(-164341),(-161575),(-113571),(-107182),(-108550),(-150509),(-147743),78566]],(-56),(-2294253),2^60⟩
def dn12 : Donors := ⟨#[23],#[11,35,47,59,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank12 : Tariff := .axes ⟨dn12,false,#[#[0,(-562457),(-251161),27367,273127,486119,666343,813799,928487]],(-22),1075943,2^60⟩ ⟨dn12,true,#[#[0,(-62742),84714,199402,281322,330474,346858,330474,281322]],(-12),346858,2^60⟩
def dn13 : Donors := ⟨#[12,25,38,51,64,77],#[],#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6]⟩
def bank13 : Tariff := .axes ⟨dn13,false,#[#[0,(-1787993),(-1840216),(-1820960),(-1816678),(-1819049),(-1836738),(-1777183),34256],#[0,(-12502),(-11633),19707,(-3623),54933,(-8155),(-7286),7481],#[0,(-35229),14155,25601,264959,100989,75611,(-30012),52978],#[0,113909,108800,2608,69774,4347,112152,69273,6955],#[0,(-151310),(-150440),(-104399),(-78355),(-102496),(-146963),(-146094),28975],#[0,870,143848,507779,723646,570705,171937,6086,6955]],(-48),(-2022739),2^60⟩ ⟨dn13,true,#[#[0,(-1773295),(-1828550),(-1808056),(-1801281),(-1801616),(-1817484),(-1761316),120392],#[0,146,33454,57656,14541,62450,12427,15193,76092],#[0,(-22742),30599,52436,276155,108922,243317,(-6144),69471],#[0,90066,130653,14112,75266,14535,163447,93143,30575],#[0,(-147425),(-144659),(-91206),(-71892),(-89579),(-133593),(-130827),78588],#[0,533844,136716,508521,714547,532199,186227,20068,27653]],(-48),(-1946858),2^60⟩
def dn14 : Donors := ⟨#[13,27,41,55,69],#[],#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5]⟩
def bank14 : Tariff := .axes ⟨dn14,false,#[#[0,(-149718),(-158878),(-110531),(-100560),(-112672),(-167053),(-169305),23692],#[0,19304,10144,985,136133,63419,(-17333),(-51070),(-60229)],#[0,(-9159),48191,447142,684659,499864,50655,(-51070),(-38231)],#[0,89741,19113,353700,594476,392185,(-41910),(-51070),(-60229)],#[0,193279,10144,475324,723935,510045,32649,(-51070),(-60229)]],(-40),(-269193),2^60⟩ ⟨dn14,true,#[#[0,(-150040),(-145750),(-108656),(-95123),(-111191),(-157889),(-156374),69436],#[0,41271,(-34461),11967,107978,(-18995),(-46602),(-71178),(-109930)],#[0,399517,30131,451255,665828,442636,41427,(-71178),(-66886)],#[0,261832,8584,320141,559045,308121,(-46602),(-71178),(-66886)],#[0,191906,8144,464263,718756,500603,46352,(-71178),(-67325)]],(-40),(-314423),2^60⟩
def dn15 : Donors := ⟨#[14,44,74],#[29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank15 : Tariff := .axes ⟨dn15,false,#[#[0,39981,72564,85770,118538,154407,74689,42227,24764],#[0,110896,50958,129222,340464,259319,71699,68202,22915],#[0,102863,65731,127803,275599,208976,72072,36986,22915]],(-24),141453,2^60⟩ ⟨dn15,true,#[#[0,66115,102087,118271,127980,154669,129259,99147,81486],#[0,134836,63988,207092,383730,232823,127721,135176,127161],#[0,114464,107659,184903,321134,203260,125412,98463,125153]],(-24),253132,2^60⟩
def dn16 : Donors := ⟨#[15,31,63],#[47,79],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank16 : Tariff := .axes ⟨dn16,false,#[#[0,(-43777),(-105489),(-237208),(-204440),159768,(-130025),(-74727),(-29529)],#[0,32768,97919,47749,114894,88355,147410,98135,130903],#[0,32768,95614,47300,115471,88802,147852,98135,130903]],(-24),(-73537),2^60⟩ ⟨dn16,true,#[#[0,90042,209317,222902,284435,346188,449002,539114,650422],#[0,197304,331748,475522,656828,778252,942092,1084092,1246746],#[0,188591,325269,467269,645557,769998,933838,1077612,1247545]],(-38),2190854,2^60⟩
def dn17 : Donors := ⟨#[16,33,50,67],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank17 : Tariff := .axes ⟨dn17,false,#[#[0,(-1903430),(-2045509),(-2044401),(-2014831),(-2042662),(-2042031),(-1892854),27818],#[0,(-67411),(-54431),(-55342),(-40243),(-63934),(-61350),(-62195),34161],#[0,(-513438),(-448048),(-511699),(-480372),(-509960),(-446893),(-508222),27068],#[0,37528,83572,2369,34102,15641,86226,16244,6956]],(-32),(-2615926),2^60⟩ ⟨dn17,true,#[#[0,(-1884732),(-2029968),(-2026962),(-1995308),(-2021429),(-2018902),(-1872200),157761],#[0,(-59357),(-49769),(-46794),(-29310),(-49791),(-40585),(-44257),90658],#[0,(-502700),(-436020),(-497167),(-463347),(-491634),(-424243),(-486101),108768],#[0,25902,88028,8060,40766,21594,90766,30508,23950]],(-32),(-2560327),2^60⟩
def dn18 : Donors := ⟨#[17,53],#[35,71],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨dn18,false,#[#[0,(-12874),(-97998),(-97412),17965,(-58789),(-77257),(-52681),(-14993)],#[0,24576,77423,328533,498083,377017,93591,45317,(-28105)]],(-16),(-28105),2^60⟩ ⟨dn18,true,#[#[0,(-2599),(-90319),(-96669),22088,(-55618),(-21235),3341,7419],#[0,259500,82671,345555,495164,335523,90781,3341,(-21235)]],(-14),3341,2^60⟩
def dn19 : Donors := ⟨#[18,37,56,75],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4]⟩
def bank19 : Tariff := .axes ⟨dn19,false,#[#[0,(-1691707),(-1741381),(-1722561),(-1716869),(-1720673),(-1737903),(-1681022),28710],#[0,(-10748),1739,3508,3478,14906,5217,3207,16439],#[0,(-319055),(-262838),(-317316),(-260237),(-315577),(-266549),(-313838),28456],#[0,17022,10477,(-270),24161,10093,39248,3207,15694]],(-32),(-2052012),2^60⟩ ⟨dn19,true,#[#[0,(-1674347),(-1727247),(-1706461),(-1699047),(-1700900),(-1716181),(-1662600),148958],#[0,(-7112),5533,4563,11066,19441,16599,11494,40947],#[0,(-309147),(-255913),(-303614),(-244025),(-298081),(-239468),(-292548),101465],#[0,4042,16126,428,26941,12219,66345,11494,24139]],(-32),(-2008301),2^60⟩
def dn20 : Donors := ⟨#[],#[19,39,59,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank20 : Tariff := .axes ⟨dn20,false,#[],(-2),32768,2^60⟩ ⟨dn20,true,#[],0,0,2^60⟩
def dn21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank21 : Tariff := .axes ⟨dn21,false,#[#[0,49530,121235,178979,207371,245942,127073,54062,24764],#[0,50038,123505,332665,465848,371041,144009,54062,32753],#[0,120946,106332,166199,358069,286480,127073,85338,22915]],(-24),230286,2^60⟩ ⟨dn21,true,#[#[0,80412,150377,207699,216813,243607,183094,112850,79266],#[0,238603,154801,366928,498298,398926,201609,112850,128283],#[0,145880,117106,245631,404868,267168,183094,153037,128283]],(-24),345096,2^60⟩
def dn22 : Donors := ⟨#[21,43,65],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank22 : Tariff := .axes ⟨dn22,false,#[#[0,(-1356),44559,103248,119712,108435,48037,3861,27293],#[0,20878,83126,86180,104108,116775,108643,38481,4743],#[0,30374,86908,237305,324193,257088,93311,31639,35811]],(-24),120635,2^60⟩ ⟨dn22,true,#[#[0,(-11586),27195,103027,128666,112043,53196,10917,33822],#[0,15381,79076,80387,110795,108986,110883,34244,(-5795)],#[0,179155,103053,247940,325209,246436,90920,25747,51673]],(-24),119903,2^60⟩
def dn23 : Donors := ⟨#[22,45,68],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank23 : Tariff := .axes ⟨dn23,false,#[#[0,(-1699438),(-1783821),(-1796349),(-1749015),(-1794610),(-1779903),(-1689489),(-10598)],#[0,(-717012),(-679089),(-691307),(-700408),(-689165),(-675611),(-709749),28858],#[0,(-400063),(-324454),(-375267),(-344414),(-373370),(-321794),(-394847),23196]],(-24),(-2870285),2^60⟩ ⟨dn23,true,#[#[0,(-1672750),(-1760327),(-1771399),(-1720966),(-1765866),(-1749262),(-1660551),188762],#[0,(-703892),(-664525),(-675597),(-682208),(-670222),(-653567),(-687746),146620],#[0,(-389270),(-312017),(-360680),(-327461),(-355147),(-300454),(-372829),117898]],(-24),(-2808754),2^60⟩
def dn24 : Donors := ⟨#[23],#[47,71],#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
def bank24 : Tariff := .axes ⟨dn24,false,#[#[0,753664,1441792,2064384,2621440,3112960,3538944,3899392,4194304]],(-24),4718592,2^60⟩ ⟨dn24,true,#[#[0,163840,262144,294912,262144,163840,0,(-229376),(-524288)]],(-6),294912,2^60⟩
def dn25 : Donors := ⟨#[24,49,74],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3]⟩
def bank25 : Tariff := .axes ⟨dn25,false,#[#[0,(-336382),(-248131),(-309289),(-246045),(-307708),(-238165),(-322985),30858],#[0,63244,18917,96029,140985,148925,105872,133648,131860],#[0,84282,52896,144288,243563,201785,74991,133648,71986]],(-24),(-174060),2^60⟩ ⟨dn25,true,#[#[0,(-324085),(-242558),(-307386),(-241929),(-307544),(-231560),(-324559),83110],#[0,65457,15302,82156,124430,110342,104405,119250,139612],#[0,52439,26971,121160,206879,131437,27207,92112,26497]],(-24),(-215432),2^60⟩
def dn26 : Donors := ⟨#[25,51,77],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3]⟩
def bank26 : Tariff := .axes ⟨dn26,false,#[#[0,14575,134619,194148,207725,222779,138097,19792,30420],#[0,29924,132602,161411,194578,192006,161127,39109,4743],#[0,23283,193079,463037,600483,499168,209656,24549,35811]],(-24),211797,2^60⟩ ⟨dn26,true,#[#[0,(-2502),81983,178282,202320,207141,132415,16007,17129],#[0,36682,122447,153135,194572,183514,161037,35440,(-1943)],#[0,382719,189802,464675,594077,470401,205104,17954,49684]],(-24),199521,2^60⟩
def dn27 : Donors := ⟨#[26,53,80],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank27 : Tariff := .axes ⟨dn27,false,#[#[0,83201,156750,129925,179196,211262,165861,64707,16543],#[0,49271,116052,442920,626459,498807,123677,(-15522),16543],#[0,91384,147812,129925,179196,211262,155664,76035,16543]],(-24),195739,2^60⟩ ⟨dn27,true,#[#[0,80997,162320,161666,192748,203054,180811,96380,82632],#[0,343745,126580,466689,650169,498906,178873,72327,82632],#[0,83897,153335,156575,192748,203054,168104,108130,82632]],(-24),275380,2^60⟩
def dn28 : Donors := ⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank28 : Tariff := .axes ⟨dn28,false,#[#[0,17789,30995,(-18157),22714,56527,84251,48536,97688],#[0,58109,15976,112305,203950,174202,66693,79899,97688]],(-16),97688,2^60⟩ ⟨dn28,true,#[#[0,71133,84836,47552,94281,111790,160394,188429,237581],#[0,88799,77188,180262,269018,235138,152746,188429,237581]],(-16),237581,2^60⟩
def dn29 : Donors := ⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank29 : Tariff := .axes ⟨dn29,false,#[#[0,(-1467399),(-1669831),(-1783524),(-1766726),(-1780779),(-1666353),(-1459728),(-101855)],#[0,(-566424),(-451736),(-325813),(-351364),(-322712),(-448259),(-559594),26716]],(-16),(-2118090),2^60⟩ ⟨dn29,true,#[#[0,(-1402762),(-1607937),(-1721352),(-1698235),(-1712880),(-1597863),(-1390983),328700],#[0,(-531400),(-416383),(-290103),(-316340),(-282637),(-406108),(-520847),275048]],(-16),(-2014575),2^60⟩
def dn30 : Donors := ⟨#[],#[29,59],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank30 : Tariff := .axes ⟨dn30,false,#[],0,0,2^60⟩ ⟨dn30,true,#[],0,0,2^60⟩
def dn31 : Donors := ⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank31 : Tariff := .axes ⟨dn31,false,#[#[0,(-1366396),(-1534472),(-1655672),(-1624088),(-1653220),(-1530994),(-1358741),(-98326)],#[0,(-489868),(-366988),(-244762),(-273895),(-241820),(-363510),(-484527),26526]],(-16),(-1897983),2^60⟩ ⟨dn31,true,#[#[0,(-1304173),(-1476330),(-1594920),(-1558358),(-1589387),(-1465264),(-1292959),306905],#[0,(-458897),(-334774),(-211820),(-242924),(-206361),(-324510),(-447831),257333]],(-16),(-1801282),2^60⟩
def dn32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank32 : Tariff := .axes ⟨dn32,false,#[#[0,(-19843),(-60527),(-157985),(-74888),(-34708),(-81432),(-180392),(-200235)],#[0,(-19843),(-63599),(-164374),(-82122),(-40843),(-87365),(-180392),(-200235)]],(-16),(-200235),2^60⟩ ⟨dn32,true,#[#[0,(-54962),(-191335),(-370014),(-427281),(-623673),(-689209),(-866114),(-989711)],#[0,(-53160),(-190307),(-367212),(-422993),(-620872),(-686408),(-865087),(-988925)]],(-16),(-990886),2^60⟩
def dn33 : Donors := ⟨#[32,65],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank33 : Tariff := .axes ⟨dn33,false,#[#[0,(-83774),(-165694),(-410086),(-556095),(-406681),(-202753),(-122926),(-38107)],#[0,81920,287442,476749,572600,483700,292452,42769,(-39151)]],(-16),(-41006),2^60⟩ ⟨dn33,true,#[#[0,(-83738),(-164494),(-408765),(-541031),(-373770),(-279268),(-78317),5831],#[0,246372,296883,505177,600845,510720,336481,87341,5753]],(-16),3603,2^60⟩
def dn34 : Donors := ⟨#[33,67],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank34 : Tariff := .axes ⟨dn34,false,#[#[0,(-82819),(-147598),(-91132),(-87503),(-76150),(-141211),(-78076),(-42)],#[0,77704,154254,63610,81738,80878,160726,73725,4742]],(-16),(-12541),2^60⟩ ⟨dn34,true,#[#[0,(-81592),(-147876),(-85249),(-85428),(-73271),(-136149),(-76936),5552],#[0,71966,152059,61871,80539,75855,158708,75078,5042]],(-16),(-11400),2^60⟩
def dn35 : Donors := ⟨#[34,69],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank35 : Tariff := .axes ⟨dn35,false,#[#[0,(-98304),(-182087),(-387591),(-368140),(-346164),(-182584),(-165221),(-45620)],#[0,134088,180943,369334,451280,407204,233165,31387,(-66917)]],(-16),(-66917),2^60⟩ ⟨dn35,true,#[#[0,(-98304),(-177239),(-391300),(-370534),(-353954),(-166637),(-137248),(-13275)],#[0,135519,216706,401013,482282,438145,269789,59360,(-38944)]],(-16),(-38944),2^60⟩
def dn36 : Donors := ⟨#[],#[35,71],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank36 : Tariff := .axes ⟨dn36,false,#[],0,0,2^60⟩ ⟨dn36,true,#[],2,49152,2^60⟩
def dn37 : Donors := ⟨#[36,73],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2]⟩
def bank37 : Tariff := .axes ⟨dn37,false,#[#[0,(-1082039),(-1212752),(-1216735),(-1264583),(-1213968),(-1209274),(-1070973),(-87997)],#[0,(-280716),(-142416),(-125710),(-87107),(-122651),(-138938),(-269650),27689]],(-16),(-1351690),2^60⟩ ⟨dn37,true,#[#[0,(-1026259),(-1161748),(-1163021),(-1208802),(-1157362),(-1150683),(-1015193),261826],#[0,(-253146),(-117657),(-98982),(-59537),(-93397),(-106591),(-242080),208377]],(-16),(-1268340),2^60⟩
def dn38 : Donors := ⟨#[37,75],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2]⟩
def bank38 : Tariff := .axes ⟨dn38,false,#[#[0,(-66185),(-139913),(-93014),(-148088),(-70859),(-148088),(-77724),(-1118)],#[0,79157,144092,70364,147519,90808,141598,62189,(-3996)]],(-16),(-3996),2^60⟩ ⟨dn38,true,#[#[0,(-71445),(-145173),(-83212),(-142123),(-65383),(-142123),(-68506),9278],#[0,77254,149426,73617,150613,89780,162337,76666,5222]],(-16),5221,2^60⟩
def dn39 : Donors := ⟨#[38,77],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2]⟩
def bank39 : Tariff := .axes ⟨dn39,false,#[#[0,(-103088),(-197509),(-490658),(-685582),(-513926),(-231907),(-142240),(-38671)],#[0,98304,393742,646616,763442,654577,377464,59152,(-39152)]],(-16),(-43936),2^60⟩ ⟨dn39,true,#[#[0,(-101693),(-195714),(-487675),(-682110),(-515508),(-356239),(-96272),6764],#[0,369316,429883,688230,802484,685669,420504,103724,5848]],(-16),2031,2^60⟩
def dn40 : Donors := ⟨#[],#[39,79],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank40 : Tariff := .axes ⟨dn40,false,#[],2,65536,2^60⟩ ⟨dn40,true,#[],0,0,2^60⟩
def chart : Sheet := ⟨frame,1024,#[15097619,15752979,15998942,16646069,16198114,18120077,16239074,18157510,17631639,18469428,12461050,18452480,12722431,18523845,20172805,20511018,12130148,22745576,12922569,23674880,20130565,18946341,12688799,32331780,17651096,19614418,20495606,23051875,12650535,46268416,12991307,22474041,20056365,18504437,21039963,37580800,14016697,19265046,20725878,36966400,15097619,27445868,15097619,21656707,24041413,16161695,15097619,37785600,16239074,22604979,17032926,22288994,15097619,27475753,18399923,26342548,17748542,16309510,15097619,58851328,15097619,16606939,23932946,22468590,18546549,28351026,15097619,21355370,17364708,29767809,15097619,56492032,15097619,17441845,24616696,22195070,18509087,29998720,15097619,52559872,20495606],#[0,0,0,(-3396259),(-4388359),(-3360649),85549,6701249,0,6664808,(-2162833),(-7272637),(-9894783),(-10667346),(-9889408),(-7273711),(-2168579),0,(-16824),(-7287984),(-11377693),(-13233018),(-13770515),(-13227485),(-11366627),(-7266439),155091,(-3405902),(-9896838),(-13234774),(-14434067),(-14765843),(-14434067),(-13223849),(-9880713),(-3354410),(-4401911),(-10667346),(-13770515),(-14765843),(-15097619),(-14765843),(-13770515),(-10656280),(-4297779),(-3371830),(-9893360),(-13233176),(-14434067),(-14765843),(-14434067),(-13222111),(-9877394),0,18145,(-7292681),(-11374215),(-13229541),(-13770515),(-13224008),(-11363149),(-7259484),0,6642097,(-2219317),(-7285410),(-9884824),(-10656280),(-9879449),(-7263278),(-2197772),6747126,0,0,148267,(-3377605),(-4350316),(-3341995),136919,6718143,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[],#[3,7,21],#[2,11,22],#[23],#[2,3,4,6,8,12,24],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11,33],#[2,17,34],#[5,7,35],#[],#[37],#[2,19,38],#[3,13,39],#[],#[],#[2,3,6,7,14,21],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[2,4,7,8,14,28],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32],#[5,13],#[2,3,6,11,22,33],#[],#[2,4,17,34],#[3,23],#[2,5,7,10,14,35],#[],#[],#[],#[2,37],#[3,5,15,25],#[2,4,19,38],#[7,11],#[2,3,6,13,26,39],#[],#[],#[3,9,27]],#[2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417842415857221494635903,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351,2417851639229258349412351]⟩

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63
open Finset PublicNineGrid
theorem chairs : chart.frame.matches freeChairs := by decide +kernel
theorem total : chart.total=1224051652 := by decide +kernel

end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63

end
section
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63
open Finset PublicNineGrid
theorem settledOriginalDivisors0 : paidDivisorPage chart freeChairs 0=true := by
 have pay1 : (chart.purse 1).quickAccept chart.frame freeChairs 1 (chart.rate 1)=true := by decide +kernel
 have pay2 : (chart.purse 2).quickAccept chart.frame freeChairs 2 (chart.rate 2)=true := acceptsTheOriginalBank _ _ _ _ _ 0 0 124 118 (by decide +kernel)
 have pay3 : (chart.purse 3).quickAccept chart.frame freeChairs 3 (chart.rate 3)=true := acceptsTheOriginalBank _ _ _ _ _ 663936 (-66360) 87 82 (by decide +kernel)
 have pay4 : (chart.purse 4).quickAccept chart.frame freeChairs 4 (chart.rate 4)=true := acceptsTheOriginalBank _ _ _ _ _ 730296 2323776 52 46 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay1
 · exact pay2
 · exact pay3
 · exact pay4

theorem settledOriginalDivisors1 : paidDivisorPage chart freeChairs 1=true := by
 have pay5 : (chart.purse 5).quickAccept chart.frame freeChairs 5 (chart.rate 5)=true := acceptsTheOriginalBank _ _ _ _ _ 730296 2323776 41 40 (by decide +kernel)
 have pay6 : (chart.purse 6).quickAccept chart.frame freeChairs 6 (chart.rate 6)=true := acceptsTheOriginalBank _ _ _ _ _ 730296 2323776 31 26 (by decide +kernel)
 have pay7 : (chart.purse 7).quickAccept chart.frame freeChairs 7 (chart.rate 7)=true := acceptsTheOriginalBank _ _ _ _ _ 730296 2323776 44 44 (by decide +kernel)
 have pay8 : (chart.purse 8).quickAccept chart.frame freeChairs 8 (chart.rate 8)=true := acceptsTheOriginalBank _ _ _ _ _ 8508240 (-7977144) 31 23 (by decide +kernel)
 apply List.all_eq_true.mpr
 intro t _
 fin_cases t
 · exact pay5
 · exact pay6
 · exact pay7
 · exact pay8

theorem settledOriginalDivisors2 : paidDivisorPage chart freeChairs 2=true := by
 have pay9 : (chart.purse 9).quickAccept chart.frame freeChairs 9 (chart.rate 9)=true := acceptsTheOriginalBank _ _ _ _ _ 1593480 2323776 28 27 (by decide +kernel)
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
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63
end
namespace ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63
open Finset PublicNineGrid
theorem bound : ∀ q : Fin 81 ≃ Fin 9 × Fin 9, q 59 = (0,0) → q 71 = (0,8) → q 79 = (8,0) →
   let w := q.trans finProdFinEquiv
   w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 ∉ ({7,9,63} : Finset (Fin 81)) → OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) ≤ 298840 := by
 intro q a b c
 let w := q.trans finProdFinEquiv
 change w 35 = 73 → w 39 = 17 → w 47 = 1 → w 19 = 62 → w 29 = 80 → w 11 = 53 → w 69 ∉ ({7,9,63} : Finset (Fin 81)) → _
 intro h35 h39 h47 h19 h29 h11 h69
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
 have cap := PublicNineGrid.originalBound chart freeChairs 298840 oneSparsePhysicalKernel.1 chairs oneSparsePhysicalKernel.2 (by decide) (by rw [total]; decide) w he (fun i => by
   by_cases e69 : i = 69
   · subst i
     have ok : ∀ s : Fin 81, s ∉ ({7,9,63} : Finset (Fin 81)) → chart.extra 69 s = true := by decide +kernel
     exact ok _ h69
   have rest : ∀ u v : Fin 81, u ≠ 69 → chart.extra u v = true := by decide +kernel
   exact rest i (w i) e69)
 have same := DelacorteNinePhysical.scorePaysTheRealSalary w
 have real : DelacorteNinePhysical.physical w = OMA.S_oeis_a261177.val 9 (fun p => (q.symm p).val+1) := DelacorteNinePhysical.unflatten q
 rw [← real]
 omega
end ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63

-- The four certificates split the possible seats of printed label 70.
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro q a b c w r s t u e z
  by_cases h7 : w 69 = 7
  · exact le_trans (ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S7.bound q a b c r s t u e z h7) (by decide : (298847 : ℕ) ≤ 298858)
  by_cases h9 : w 69 = 9
  · exact le_trans (ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S9.bound q a b c r s t u e z h9) (by decide : (298845 : ℕ) ≤ 298858)
  by_cases h63 : w 69 = 63
  · exact le_trans (ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4P69S63.bound q a b c r s t u e z h63) (by decide : (298854 : ℕ) ≤ 298858)
  have h : w 69 ∉ ({7,9,63} : Finset (Fin 81)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h7,h9,h63⟩
  exact le_trans (ElevenPhysicalPinsNearBoard.RealNineGridDual.ReifiedOriginal.VerifiedH4F69X7Y9Y63.bound q a b c r s t u e z h) (by decide : (298840 : ℕ) ≤ 298858)
