import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
If eliminating a few cells and their reflections certifies the four new
distances, any counterexample has a rook in one of the eliminated cells.
We recurse on each of these possibilities. The branches may overlap.

Half-turn invariant rook boards of orders 15, 17, 19 and 21.
Following a suggestion from ChatGPT 6.3 Astra Pro, normalize by transpose
and reflection. The kernel checks the remaining alternatives directly.
Codex and its subagents derived and verified the search and certificates.

Each branch queries a row or column and fixes the opposite cell too.
The mask includes all possible rooks, so a displacement absent from this
mask is necessarily new.
-/
namespace RookTree20
open Finset

abbrev Cell := ℕ × ℕ
def addr (z : Cell) := 64*z.1 + z.2
def delta (i j : ℕ) := (i-j)+(j-i)
def dst (a b : Cell) := delta a.1 b.1 ^ 2 + delta a.2 b.2 ^ 2
def mirror (n : ℕ) (a : Cell) : Cell := (n-1-a.1,n-1-a.2)
def view (x y : Cell) : Cell := (x.1,y.2)

def col0 (n : ℕ) := ((1 <<< (64*n)) - 1) / ((1 <<< 64) - 1)
def whole (n : ℕ) := col0 n * ((1 <<< n) - 1)
def band (n i : ℕ) := ((1 <<< n) - 1) <<< (64*i)
def strip (n j : ℕ) := col0 n <<< j

def gridOK (n : ℕ) : Prop :=
  ∀ i j : Fin n, (whole n).testBit (addr (i.val,j.val)) = true ∧
    ∀ z : Fin n,
      (i ≠ z → (band n z.val).testBit (addr (i.val,j.val)) = false) ∧
      (j ≠ z → (strip n z.val).testBit (addr (i.val,j.val)) = false)

def fixCell (n mask : ℕ) (z : Cell) :=
  let clear := band n z.1 ||| strip n z.2
  (mask ^^^ (mask &&& clear)) ||| (1 <<< addr z)

structure Frame where
  mask : ℕ
  anchors : List Cell

def start (n : ℕ) : Frame :=
  let c : Cell := (n/2,n/2)
  ⟨fixCell n (whole n) c,[c]⟩

def addPair (n : ℕ) (f : Frame) (z : Cell) : Frame :=
  let a := if z.1 < n/2 then z else mirror n z
  ⟨fixCell n (fixCell n f.mask z) (mirror n z), a :: mirror n a :: f.anchors⟩

def quiet (mask d : ℕ) : Bool := (mask &&& (mask >>> d)) == 0

def quietPair (mask w : ℕ) : Bool :=
  let i := w / 32
  let j := w % 32
  w == 0 || (quiet mask (64*i+j) && quiet mask (64*i-j) &&
    quiet mask (64*j+i) && quiet mask (64*j-i))

def includes (w d h : ℕ) : Prop :=
  (w/32 = d ∧ w%32 = h) ∨ (w/32 = h ∧ w%32 = d)

def pattern (table k : ℕ) := table >>> (30*k)

def tableOK (n table : ℕ) : Prop :=
  ∀ i j : Fin n, 0 < i.val → 0 < j.val →
    let b := pattern table (i.val^2 + j.val^2)
    includes (b%1024) i.val j.val ∨
    includes ((b>>>10)%1024) i.val j.val ∨
    includes ((b>>>20)%1024) i.val j.val

def absent (table mask k : ℕ) : Bool :=
  let b := pattern table k
  quietPair mask (b%1024) && quietPair mask ((b>>>10)%1024) &&
    quietPair mask ((b>>>20)%1024)

def candidates (x y : Cell) : List Cell → List ℕ
  | [] => []
  | z::zs => if z.1 = x.1 ∨ z.1 = y.1 then candidates x y zs else
    dst (view x y) z :: dst (view y x) z :: candidates x y zs

def scan (table mask : ℕ) : List ℕ → List ℕ → Bool
  | [], seen => decide (4 ≤ seen.length)
  | d::ds, seen =>
      if 4 ≤ seen.length then true
      else if absent table mask d && !(seen.contains d) then
        scan table mask ds (d::seen)
      else scan table mask ds seen

def leaf (n table : ℕ) (f : Frame) (tape : ℕ) : Bool :=
  match f.anchors[2*((tape>>>1)%8)]?, f.anchors[(tape>>>4)%16]? with
  | some x,some y => decide (x.1 ≠ y.1 ∧ n-1-x.1 ≠ x.1 ∧ n-1-y.1 ≠ y.1 ∧
      n-1-x.1 ≠ y.1) && scan table f.mask (candidates x y f.anchors) []
  | _,_ => false


def walk (next : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, tape => tape
  | k+1, tape => next k (walk next k tape)

def query (col : Bool) (x y : ℕ) : Cell := if col then (y,x) else (x,y)


-- Besides row and column queries one may offer a short list of cells.
-- Either the solution is immediate after their deletion from the mask,
-- or an actual rook occupies one of them.
def chosen (packet j : ℕ) : Cell :=
  let bits := packet >>> (18+9*j)
  ((bits>>>5)%16, bits%32)

def without (n mask : ℕ) (z : Cell) : ℕ :=
  if z.1 < n ∧ z.2 < n then
    mask ^^^ (1 <<< addr z) ^^^ (1 <<< addr (mirror n z))
  else mask

def thin (n mask tape : ℕ) : ℕ → ℕ
  | 0 => mask
  | j+1 => without n (thin n mask tape j) (chosen tape j)

def run (n table : ℕ) : ℕ → Frame → ℕ → ℕ
  | 0, f, tape =>
    if tape.testBit 0 && leaf n table f tape then tape >>> 8 else 0
  | fuel+1, f, tape =>
    if tape.testBit 0 then
      if leaf n table f tape then tape >>> 8 else 0
    else if tape = 0 then 0 else
      let x := (tape>>>1)%16
      if x = 15 then
        let count := (tape>>>14)%16
        let g : Frame := ⟨thin n f.mask tape count, f.anchors⟩
        if leaf n table g (tape>>>6) then
          walk (fun j t => run n table fuel (addPair n f (chosen tape j)) t)
            count (tape>>>(18+9*count))
        else 0
      else if x < n then
        walk (fun y t =>
          let z := query (tape.testBit 5) x y
          if f.mask.testBit (addr z) then run n table fuel (addPair n f z) t else t)
          n (tape>>>6)
      else 0

def second (a b : ℕ) : Cell := if a = 0 then (1,b) else (b,0)

def valid (n table a : ℕ) (chunks : List ℕ) : Prop :=
  ∀ b : Fin n,
    let f := addPair n (start n) (0,a)
    let z := second a b.val
    a ≤ min b.val (n-1-b.val) → f.mask.testBit (addr z) = true →
      run n table 5 (addPair n f z) (chunks.getD b.val 0) ≠ 0

end RookTree20

namespace RookTree20
open Finset

variable {n table : ℕ} {p : Equiv.Perm (Fin n)}

def cell (p : Equiv.Perm (Fin n)) (i : Fin n) : Cell := (i.val,(p i).val)
def rook (p : Equiv.Perm (Fin n)) (z : Cell) := ∃ i, z = cell p i
def central (p : Equiv.Perm (Fin n)) := ∀ i : Fin n, p i.rev = (p i).rev
def fits (p : Equiv.Perm (Fin n)) (mask : ℕ) :=
  ∀ i, mask.testBit (addr (cell p i)) = true
def realizes (p : Equiv.Perm (Fin n)) (f : Frame) :=
  fits p f.mask ∧ ∀ z ∈ f.anchors, rook p z

lemma central_of (p : Equiv.Perm (Fin n)) (hp : Fin.revPerm * p * Fin.revPerm = p) :
    central p := by
  intro i
  have h := DFunLike.congr_fun hp i.rev
  change (p i.rev.rev).rev = p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

lemma fixed {p : Equiv.Perm (Fin n)} (hp : central p) (hn : Odd n) (i : Fin n) :
    (p i).val = n/2 ↔ i.val = n/2 := by
  obtain ⟨k,hk⟩ := hn
  have eq (r : Fin n) : r.val = n / 2 ↔ r.rev = r := by
    rw [← Fin.val_inj, Fin.val_rev]
    omega
  rw [eq,eq,← hp,p.injective.eq_iff]

lemma rook_flip (hp : central p) {z : Cell} (h : rook p z) : rook p (mirror n z) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i.rev,?_⟩
  simp only [cell,mirror,hp i,Prod.mk.injEq,Fin.val_rev]
  omega

lemma fits_fix (hg : gridOK n) {mask : ℕ} (hm : fits p mask) {z : Cell} (hz : rook p z) :
    fits p (fixCell n mask z) := by
  obtain ⟨i,rfl⟩ := hz
  intro j
  by_cases h : j = i
  · subst j
    simp [fixCell,Nat.testBit_or,Nat.testBit_shiftLeft]
  have row := ((hg j (p j)).2 i).1 h
  have col := ((hg j (p j)).2 (p i)).2 (p.injective.ne h)
  have bit := hm j
  simp only [cell] at bit
  simp [fixCell,cell,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,row,col,bit]

lemma realizes_start (hp : central p) (hn : Odd n) (hg : gridOK n) (hn3 : 3 ≤ n) :
    realizes p (start n) := by
  let i : Fin n := ⟨n/2, by omega⟩
  have hr : rook p (n/2,n/2) := by
    refine ⟨i,?_⟩
    have hpi := (fixed hp hn i).2 rfl
    simp only [cell,hpi]
    rfl
  refine ⟨fits_fix hg (fun j => (hg j (p j)).1) hr,?_⟩
  intro z hz
  have eq : z = (n/2,n/2) := List.mem_singleton.mp hz
  rw [eq]
  exact hr

lemma realizes_pair (hp : central p) (hg : gridOK n) {f : Frame} (hf : realizes p f)
    {z : Cell} (hz : rook p z) : realizes p (addPair n f z) := by
  refine ⟨fits_fix hg (fits_fix hg hf.1 hz) (rook_flip hp hz),?_⟩
  have ha : rook p (if z.1 < n / 2 then z else mirror n z) := by
    split
    · exact hz
    · exact rook_flip hp hz
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  · exact ha
  rcases List.mem_cons.mp h with rfl|h'
  · exact rook_flip hp ha
  · exact hf.2 _ h'

lemma quiet_forbidden {mask a b d : ℕ} (ha : mask.testBit a = true)
    (hb : mask.testBit b = true) (he : a + d = b) (hq : quiet mask d = true) : False := by
  have hm : mask &&& (mask >>> d) = 0 := by simpa [quiet] using hq
  have hit : (mask >>> d).testBit a = true := by
    rw [Nat.testBit_shiftRight]
    have he' : d+a=b := by omega
    simp only [he',hb]
  have h : (mask &&& (mask >>> d)).testBit a = true := by rw [Nat.testBit_and,ha,hit]; rfl
  rw [hm] at h
  simp at h

lemma block_pair {mask a b w i j : ℕ} (ha : mask.testBit a = true) (hb : mask.testBit b = true)
    (hi : 0 < i) (hw : includes w i j)
    (hg : a + (64*i+j) = b ∨ a + (64*i-j) = b) (hq : quietPair mask w = true) : False := by
  have hn : w ≠ 0 := by
    intro h
    subst w
    simp [includes] at hw
    omega
  simp only [quietPair, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hq
  rcases hq with hq|⟨⟨⟨e1,e2⟩,e3⟩,e4⟩
  · contradiction
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hg with h|h
    · exact quiet_forbidden ha hb h e1
    · exact quiet_forbidden ha hb h e2
  · rcases hg with h|h
    · exact quiet_forbidden ha hb h e3
    · exact quiet_forbidden ha hb h e4

lemma block (ht : tableOK n table) (small : n ≤ 21) {mask : ℕ} (hf : fits p mask)
    {i j : Fin n} (hij : i < j)
    (ha : absent table mask (dst (cell p i) (cell p j)) = true) : False := by
  have hne := p.injective.ne hij.ne
  let d := delta i.val j.val
  let h := delta (p i).val (p j).val
  have hd : 0 < d := by unfold d delta; omega
  have hh : 0 < h := by unfold h delta; omega
  have hg : addr (cell p i) + (64*d+h) = addr (cell p j) ∨
      addr (cell p i) + (64*d-h) = addr (cell p j) := by
    simp only [addr,cell,d,h,delta]
    omega
  have hs := ht ⟨d,by unfold d delta; omega⟩ ⟨h,by unfold h delta; omega⟩ hd hh
  simp only [absent, Bool.and_eq_true] at ha
  rcases hs with h|h|h
  · exact block_pair (hf i) (hf j) hd h hg ha.1.1
  · exact block_pair (hf i) (hf j) hd h hg ha.1.2
  · exact block_pair (hf i) (hf j) hd h hg ha.2

end RookTree20

namespace RookTree20
open Finset
variable {n table : ℕ} {p : Equiv.Perm (Fin n)}

def score (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def board (p : Equiv.Perm (Fin n)) :=
  (univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).image (score p)

def Win (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (board (p * Equiv.swap x y) \ board p).card

lemma sq_dist (i j : ℕ) :
    ((i : ℤ) - j)^2 = (delta i j : ℤ)^2 := by
  unfold delta
  rcases le_total i j with h|h
  · have he : ((i : ℤ) - j) = -(((i-j)+(j-i) : ℕ) : ℤ) := by omega
    rw [he,neg_sq]
  · have he : ((i : ℤ) - j) = (((i-j)+(j-i) : ℕ) : ℤ) := by omega
    rw [he]

lemma coord (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    score p (i,j) = (dst (cell p i) (cell p j) : ℤ) := by
  change ((i : ℤ) - j)^2 + ((p i : ℤ) - p j)^2 = _
  simp only [sq_dist,dst,cell,Nat.cast_add,Nat.cast_pow]

lemma occurs (p : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (dst (cell p i) (cell p j) : ℤ) ∈ board p := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,coord p i j⟩
  · refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
    rw [coord]
    have e : ∀ a b : ℕ, delta a b = delta b a := fun _ _ => Nat.add_comm _ _
    simp only [dst,cell]
    rw [e j.val i.val,e (p j).val (p i).val]

lemma not_old (ht : tableOK n table) (small : n ≤ 21)
    {mask k : ℕ} (hf : fits p mask) (ha : absent table mask k = true) :
    (k : ℤ) ∉ board p := by
  intro he
  obtain ⟨⟨i,j⟩,h,hij⟩ := mem_image.mp he
  rw [coord] at hij
  have eq : dst (cell p i) (cell p j) = k := by exact_mod_cast hij
  rw [← eq] at ha
  exact block ht small hf (mem_filter.mp h).2 ha

lemma present {x y : Fin n} {s : List Cell} (hs : ∀ z ∈ s, rook p z)
    {d : ℕ} (hd : d ∈ candidates (cell p x) (cell p y) s) :
    (d : ℤ) ∈ board (p * Equiv.swap x y) := by
  induction s with
  | nil => contradiction
  | cons z zs ih =>
    have tail := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    obtain ⟨j,rfl⟩ := hs z List.mem_cons_self
    rw [candidates] at hd
    split at hd
    · exact tail hd
    · rename_i hne
      have hj : j ≠ x ∧ j ≠ y := by simp only [cell] at hne; omega
      have hx := occurs (p * Equiv.swap x y) hj.1.symm
      have hy := occurs (p * Equiv.swap x y) hj.2.symm
      have ex : cell (p * Equiv.swap x y) x = view (cell p x) (cell p y) := by simp [cell,view]
      have ey : cell (p * Equiv.swap x y) y = view (cell p y) (cell p x) := by simp [cell,view]
      have ej : cell (p * Equiv.swap x y) j = cell p j := by
        simp [cell,Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
      rw [ex,ej] at hx
      rw [ey,ej] at hy
      rcases List.mem_cons.mp hd with h|h
      · rw [h]; exact hx
      rcases List.mem_cons.mp h with h|h
      · rw [h]; exact hy
      exact tail h

lemma scan_card {mask : ℕ} (B : Finset ℤ) {ds seen : List ℕ}
    (ok : ∀ d ∈ ds, absent table mask d = true → (d : ℤ) ∈ B)
    (hit : ∀ d ∈ seen, (d : ℤ) ∈ B) (nd : seen.Nodup)
    (hs : scan table mask ds seen = true) : 4 ≤ B.card := by
  have done (a : List ℕ) (h : ∀ d ∈ a, (d : ℤ) ∈ B) (hd : a.Nodup) (len : 4 ≤ a.length) :
      4 ≤ B.card := by
    rw [← List.toFinset_card_of_nodup hd] at len
    refine len.trans (card_le_card_of_injOn (fun z : ℕ => (z : ℤ)) ?_ ?_)
    · exact fun z hz => h z (List.mem_toFinset.mp hz)
    · intro x hx y hy hxy
      change (x : ℤ) = (y : ℤ) at hxy
      exact_mod_cast hxy
  induction ds generalizing seen with
  | nil =>
    rw [scan,decide_eq_true_eq] at hs
    exact done _ hit nd hs
  | cons d ds ih =>
    have h := fun i hi => ok i (List.mem_cons_of_mem d hi)
    rw [scan] at hs
    split at hs
    · exact done _ hit nd (by assumption)
    split at hs
    · rename_i good
      have ha : absent table mask d = true ∧ d ∉ seen := by simpa using good
      refine ih h ?_ (List.nodup_cons.mpr ⟨ha.2,nd⟩) hs
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ok _ List.mem_cons_self ha.1
      · exact hit z hz
    · exact ih h hit nd hs

lemma closes (ht : tableOK n table) (small : n ≤ 21) {f : Frame} (hf : realizes p f)
    {tape : ℕ} (h : leaf n table f tape = true) : Win p := by
  unfold leaf at h
  split at h
  · rename_i x y hx hy
    obtain ⟨i,rfl⟩ := hf.2 x (List.mem_of_getElem? hx)
    obtain ⟨j,rfl⟩ := hf.2 y (List.mem_of_getElem? hy)
    rw [Bool.and_eq_true] at h
    have good := of_decide_eq_true h.1
    simp only [cell] at good
    refine ⟨i,j,by omega,?_,?_⟩
    · rintro k (rfl|rfl)
      · simp only [← Fin.val_inj,Fin.val_rev]
        omega
      · simp only [← Fin.val_inj,Fin.val_rev]
        omega
    · refine scan_card _ ?_ ?_ List.nodup_nil h.2
      · intro d hd ha
        exact mem_sdiff.mpr ⟨present hf.2 hd,not_old ht small hf.1 ha⟩
      · simp
  · contradiction

end RookTree20

namespace RookTree20
variable {n : ℕ} {p : Equiv.Perm (Fin n)}

lemma test_one {a b : ℕ} (hne : a ≠ b) :
    ((1 : ℕ) <<< a).testBit b = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · have hb : b-a ≠ 0 := by omega
    simp [h]
    exact Bool.eq_false_iff.mpr fun hbit => hb (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit)
  · simp [h]

lemma addr_miss (small : n ≤ 21) {z : Cell} (hz : z.2 < n) (h : ¬ rook p z)
    (i : Fin n) : addr z ≠ addr (cell p i) := by
  intro he
  apply h
  refine ⟨i,?_⟩
  simp only [cell,addr] at he
  apply Prod.ext
  · change z.1 = i.val
    omega
  · change z.2 = (p i).val
    omega

lemma fits_without (hp : central p) (small : n ≤ 21) {mask : ℕ} {z : Cell}
    (hf : fits p mask) (hz : ¬ rook p z) : fits p (without n mask z) := by
  unfold without
  split
  · rename_i valid
    have hm : ¬ rook p (mirror n z) := by
      intro h
      have hh := rook_flip hp h
      have eq : mirror n (mirror n z) = z := by
        apply Prod.ext <;> simp only [mirror] <;> omega
      rw [eq] at hh
      exact hz hh
    intro i
    have a := test_one (addr_miss small valid.2 hz i)
    have b := test_one (addr_miss small (by simp only [mirror]; omega) hm i)
    rw [Nat.testBit_xor, Nat.testBit_xor, a, b, hf i]
    rfl
  · exact hf

lemma fits_thin (hp : central p) (small : n ≤ 21) {mask tape cnt : ℕ} (hf : fits p mask)
    (hn : ¬ ∃ i < cnt, rook p (chosen tape i)) :
    fits p (thin n mask tape cnt) := by
  induction cnt with
  | zero => exact hf
  | succ j ih =>
    rw [thin]
    refine fits_without hp small (ih ?_) (fun h => hn ⟨j, Nat.lt_succ_self _, h⟩)
    rintro ⟨i,hi,h⟩
    exact hn ⟨i, Nat.lt_succ_of_lt hi,h⟩

end RookTree20

namespace RookTree20
open Finset
variable {n table : ℕ} {p : Equiv.Perm (Fin n)}

lemma walk_pick {next : ℕ → ℕ → ℕ} (hz : ∀ k, next k 0 = 0)
    {n tape : ℕ} (h : walk next n tape ≠ 0) {y : ℕ} (hy : y < n) :
    ∃ t, next y t ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with a|rfl
    · refine ih ?_ a
      intro eq
      rw [eq,hz] at h
      contradiction
    · exact ⟨_,h⟩

lemma zero_tape (fuel n table : ℕ) (f : Frame) : run n table fuel f 0 = 0 := by
  cases fuel <;> simp [run]

lemma valid_query (p : Equiv.Perm (Fin n)) (col : Bool) (x : ℕ) (hx : x < n) :
    ∃ y : Fin n, rook p (query col x y.val) := by
  let i : Fin n := ⟨x,hx⟩
  cases col
  · exact ⟨p i,i,rfl⟩
  · refine ⟨p.symm i,p.symm i,?_⟩
    simp [cell,query,i]

lemma reached {f : Frame} (hf : realizes p f) {z : Cell} (hz : rook p z) :
    f.mask.testBit (addr z) = true := by
  obtain ⟨i,rfl⟩ := hz
  exact hf.1 i

lemma run_sound (hp : central p) (hg : gridOK n) (ht : tableOK n table) (small : n ≤ 21)
    {fuel tape : ℕ} {f : Frame} (hf : realizes p f) (h : run n table fuel f tape ≠ 0) : Win p := by
  induction fuel generalizing f tape with
  | zero =>
    rw [run] at h
    split at h
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      exact closes ht small hf ok.2
    · contradiction
  | succ fuel ih =>
    rw [run] at h
    split at h
    · split at h
      · exact closes ht small hf (by assumption)
      · contradiction
    split at h
    · contradiction
    dsimp only at h
    split at h
    · split at h
      · rename_i hk
        by_cases hh : ∃ j < (tape>>>14)%16, rook p (chosen tape j)
        · obtain ⟨j,hj,hz⟩ := hh
          let next := fun i t => run n table fuel (addPair n f (chosen tape i)) t
          have hnext : ∀ i, next i 0 = 0 := fun _ => zero_tape _ _ _ _
          obtain ⟨t,ht'⟩ := walk_pick hnext h hj
          exact ih (realizes_pair hp hg hf hz) ht'
        · exact closes (f := ⟨thin n f.mask tape ((tape>>>14)%16), f.anchors⟩)
            ht small ⟨fits_thin hp small hf.1 hh,hf.2⟩ hk
      · contradiction
    split at h
    · rename_i hx
      let x := (tape>>>1)%16
      let col := tape.testBit 5
      let next := fun y t =>
        let z := query col x y
        if f.mask.testBit (addr z) then run n table fuel (addPair n f z) t else t
      have hz : ∀ k, next k 0 = 0 := by
        intro k
        dsimp only [next]
        split
        · exact zero_tape _ _ _ _
        · rfl
      obtain ⟨y,hy⟩ := valid_query p col x hx
      obtain ⟨t,hnext⟩ := walk_pick hz h y.isLt
      dsimp only [next] at hnext
      rw [if_pos (reached hf hy)] at hnext
      exact ih (realizes_pair hp hg hf hy) hnext
    · contradiction

def covered (n table : ℕ) : Prop :=
  ∀ a : ℕ, a < n/2 → ∃ chunks : List ℕ, valid n table a chunks

end RookTree20

namespace RookTree20
open Finset
variable {n table : ℕ} {p : Equiv.Perm (Fin n)}

lemma mirror_inv (hp : central p) : central p.symm := by
  intro i
  apply p.injective
  rw [hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma tr_subset (p : Equiv.Perm (Fin n)) : board p ⊆ board p.symm := by
  intro d hd
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hd
  have hm : i < j := (mem_filter.mp h).2
  have hr := occurs p.symm (p.injective.ne hm.ne)
  rw [coord]
  simp only [dst,cell,Equiv.symm_apply_apply] at hr ⊢
  rw [add_comm]
  exact hr

lemma board_tr (p : Equiv.Perm (Fin n)) : board p.symm = board p :=
  Subset.antisymm (tr_subset p.symm) (tr_subset p)

lemma unturn (hp : central p) (h : Win p.symm) : Win p := by
  obtain ⟨x,y,ne,legal,more⟩ := h
  refine ⟨p.symm x,p.symm y,p.symm.injective.ne ne,?_,?_⟩
  · intro i hi hh
    apply legal (p i)
    · simpa only [Equiv.eq_symm_apply] using hi
    · rw [← hp]
      simpa only [Equiv.eq_symm_apply] using hh
  · have eq : (p * Equiv.swap (p.symm x) (p.symm y)).symm = p.symm * Equiv.swap x y := by
      apply Equiv.ext
      intro i
      apply (p * Equiv.swap (p.symm x) (p.symm y)).injective
      rw [Equiv.apply_symm_apply]
      by_cases hx : i = x
      · subst i
        simp
      by_cases hy : i = y
      · subst i
        simp
      simp [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne
        (p.symm.injective.ne hx) (p.symm.injective.ne hy)]
    rw [← eq,board_tr,board_tr] at more
    exact more

def low (a : Fin n) : ℕ := min a.val (n-1-a.val)

variable [NeZero n]

lemma lower_half (hp : central p) (hg : gridOK n) (ht : tableOK n table)
    (hn : Odd n) (large : 3 ≤ n) (small : n ≤ 21)
    (hc : covered n table) (norm : low (p 0) ≤ low (p.symm 0))
    (ha : (p 0).val < n/2) : Win p := by
  obtain ⟨chunks,hchunks⟩ := hc _ ha
  have hfirst := realizes_pair hp hg (realizes_start hp hn hg large)
    (show rook p (0,(p 0).val) from ⟨0,rfl⟩)
  obtain ⟨b,hb,lo⟩ : ∃ b : Fin n, rook p (second (p 0).val b.val) ∧ (p 0).val ≤ low b := by
    by_cases h : (p 0).val = 0
    · let i : Fin n := ⟨1,by omega⟩
      refine ⟨p i,⟨i,?_⟩,by omega⟩
      simp [second,h,cell,i]
    · refine ⟨p.symm 0,⟨p.symm 0,?_⟩,?_⟩
      · simp [second,h,cell]
      · unfold low at *
        omega
  exact run_sound hp hg ht small (realizes_pair hp hg hfirst hb)
    (hchunks b lo (reached hfirst hb))

omit [NeZero n] in
lemma board_reflect (p : Equiv.Perm (Fin n)) : board (Fin.revPerm * p) = board p := by
  unfold board
  apply Finset.image_congr
  rintro ⟨i,j⟩ _
  rw [coord,coord]
  have h : delta (p i).rev.val (p j).rev.val = delta (p i).val (p j).val := by
    simp only [delta,Fin.val_rev]
    omega
  change ((delta i.val j.val ^ 2 + delta (p i).rev.val (p j).rev.val ^ 2 : ℕ) : ℤ) =
    ((delta i.val j.val ^ 2 + delta (p i).val (p j).val ^ 2 : ℕ) : ℤ)
  rw [h]

lemma oriented (hp : central p) (hg : gridOK n) (ht : tableOK n table)
    (hn : Odd n) (large : 3 ≤ n) (small : n ≤ 21) (hc : covered n table)
    (norm : low (p 0) ≤ low (p.symm 0)) : Win p := by
  by_cases lo : (p 0).val < n/2
  · exact lower_half hp hg ht hn large small hc norm lo
  have hmid : (p 0).val ≠ n/2 := (fixed hp hn 0).not.mpr (by simp only [Fin.val_zero]; omega)
  have hr : central (Fin.revPerm * p) := by
    intro i
    change (p i.rev).rev = (p i).rev.rev
    rw [hp]
  let r : Equiv.Perm (Fin n) := Fin.revPerm * p
  have ne : low (r 0) ≤ low (r.symm 0) := by
    change low (p 0).rev ≤ low (p.symm (0 : Fin n).rev)
    rw [mirror_inv hp]
    simp only [low,Fin.val_rev] at norm ⊢
    omega
  have l : (r 0).val < n/2 := by
    change (p 0).rev.val < n/2
    rw [Fin.val_rev]
    omega
  obtain ⟨x,y,hne,hlegal,win⟩ := lower_half hr hg ht hn large small hc ne l
  rw [mul_assoc,board_reflect,board_reflect] at win
  exact ⟨x,y,hne,hlegal,win⟩

lemma solve (hp : central p) (hg : gridOK n) (ht : tableOK n table)
    (hn : Odd n) (large : 3 ≤ n) (small : n ≤ 21) (hc : covered n table) : Win p := by
  rcases le_total (low (p 0)) (low (p.symm 0)) with h|h
  · exact oriented hp hg ht hn large small hc h
  · exact unturn hp (oriented (mirror_inv hp) hg ht hn large small hc h)

end RookTree20

namespace RookTree20

def span (n table a : ℕ) (chunks : List ℕ) (lo len : ℕ) : Prop :=
  ∀ j : Fin len,
    let b := lo + j.val
    let f := addPair n (start n) (0,a)
    let z := second a b
    a ≤ min b (n-1-b) → f.mask.testBit (addr z) = true →
      run n table 5 (addPair n f z) (chunks.getD b 0) ≠ 0

theorem slice {n table a lo len : ℕ} {chunks : List ℕ} (h : span n table a chunks lo len)
    {b : ℕ} (hb : lo ≤ b ∧ b < lo+len) :
    let f := addPair n (start n) (0,a)
    let z := second a b
    a ≤ min b (n-1-b) → f.mask.testBit (addr z) = true →
      run n table 5 (addPair n f z) (chunks.getD b 0) ≠ 0 := by
  have h' := h ⟨b-lo,by omega⟩
  dsimp only at h'
  rw [Nat.add_sub_of_le hb.1] at h'
  exact h'

end RookTree20

namespace RookTree20

namespace N15
def table : ℕ := 0x1ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc0000000000001ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c0000000000000000000000000006b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca0000000000000000000000000000000000000000001ab00000000000018c000000000000000000000000000000000000000000000000000000000000000000000000000000007240000000000000000000000000000000000000000000000000000000006a800000000000000000000000000062c00000000000000000000000000000000001c80000000000000000000000000000000000000000000000000000000000000000000000001a90000000000000000000000000000000000071c000018a00000000000016b000000000000000000000000000000000000000000000000000000000000000006a000001c6000000000000000000000000000000000000000000000000006240000000000000000000000001c55a800000000000000000001a70000000000000000000000000000000000000000001c4000000000000000000000000000188000000000000000001c3698000000000000000000016900000000007094a0000000000000000000070400000000000000000001a50000061c0000000000000000000000000000000000000000000000000000001a45a000000000000000000000000000052400001860000000000001a30000000000000000000000000000000000068800000000000000000685670000061400000000000000000000000000000000001480000000000001290000000000001840000000000000000000059800000000000000000000000000060c00000000000000000000000000051c0000182000000000000165001814a00000000000000000000000000000000000000000000000000000000005900000146000000000000000000000000000000000000000058d270000000000001080000000000000000016251400000000000000000001610000000000000000000000000000000000049800001440000000000000000000041c00000000000000000000000000050c00000000000000000001250000000000001420000000000000000000050400001060000000000000e70000049000000000000000000000000000000000000000000000000001230000041400000000000000000000000012239800000000000000000001210000000000001040000000000000000000000000000000000000000000e50000040c00000c60000000000000000000000000001020000000000000000010139000000000000000000000000000031400000000000000000000e30000000000000000000000000000000000038800000c40000000000384a50000000000000000000000000000000000030c00000000000000000000000000029000000c20000000000000000000030400000000000000000000a30000000000000840000000000000000000028800000000000000000000a10000020c0000000000000000000000000000000000082000000000000063000002040000000000000000000000000001880000000000000000000061000000000000042000000000000000000001040000000000000000000021000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
section

theorem grid : gridOK 15 := by
  unfold gridOK
  decide +kernel

theorem checked : tableOK 15 table := by
  unfold tableOK includes
  decide +kernel

def tapes0 : List ℕ := [
  0,
  0x98928283b08455e05050505130515151515151551184,
  0x92a04485e,
  0x105175750904815e60988885e,
  0x8a83a383b049a413057814159a822690500de,
  0x20ed284107781c5e04c426ef03a3a84d862261288842705785c9dc41cda6126905015e1505472588abc8e2eea8e4ea426930844150579d48620af0a82b0d448d409b4cc612690640de,
  0x115476507369849a41425789c8620af129a82b08da6126905485e,
  0,
  0x45c1dd584da61269050d5e25251721882bc0a0a0acc46a04da6126905c85e,
  0x1054721882bc6e441057815cc8c20af13918415e65656199890de0722082bc8e4310578162,
  0x8a8281914415e25173761269148266af33582ad50a3140de,
  0x5949422af03928455e1722882bcca4510578545d5d1c9a442099abc0acd60ab5426d36185c0de,
  0x26a2a2eae2ef26b165795c5d82a3269248a4163578d50cd4550d9ac142204da612690600de,
  0x115350517460a0bc0a0a2e8c1257814940c4,
  0]

theorem ok0_0 : span 15 table 0 tapes0 0 15 := by
  unfold span
  decide +kernel

theorem ok0 : valid 15 table 0 tapes0 := by
  intro b
  exact slice (b := b.val) ok0_0 (by omega)

def tapes1 : List ℕ := [
  0,
  0x4c4c414140cc414140c4c4,
  0x20a4aa292821057998c322178949494941414942,
  0x8183b08505e21094885e,
  0x24a4a424316088c0de,
  0x414dc8824af23b9b0898482f23910495e4722092bc0a0ec2105781414142,
  0xa3a383a0850263057814dcca22af1282914582b11889485e,
  0,
  0x838b8ac4640af0a9b994505e5722892bc6a0a824c160ac542411889cc5e,
  0x93910415e3722092bc4a0a44125791c8824af1b930415e29220a3bcc2105781414142,
  0x2aeae0e862b150904686af2bab8b04444af1aab98c415e35356612452281309584de,
  0x137373707158a84823425785c9c582222578dd44282f1aa3b08505e056112856291288d84de,
  0x2a6c2ea2a6a2c150a04c2253578544626af029a82ab0495e5755892bc6a8211378150682160ac50261188a04de,
  0x819282a09b0415e13032551082bc86a210378d4c44,
  0]

theorem ok1_0 : span 15 table 1 tapes1 0 15 := by
  unfold span
  decide +kernel

theorem ok1 : valid 15 table 1 tapes1 := by
  intro b
  exact slice (b := b.val) ok1_0 (by omega)

def tapes2 : List ℕ := [
  0,
  0,
  0x44d0d1a226f1ab04415e610566b04815e3546882bc4a8d1057814840c842,
  0x58448206f21a2c415e47154305608b45021403780cc55c1c9a4120578140d024d221045a2b1188600de,
  0x8992444de430726904815e1747272690c8260af218cab441de1559568a0bc0ac1321348641505785dcc1c9d9a4d21905015e47277327369849a4142579c51c149a4320982bce64e4d20902bc824110578142,
  0x828b949b4c24c2f120415e075709194598489de66b049064af2893b8b2a0c505e17369849a4420a82bc2e8e8ecd60984c95e474766b04895e71077107369849a41405790d0e4d8628ef33582483257814142,
  0x22a122a4a22113bc2a8617578cc49205781d841d45c5026d3093482a4af0a82b8829b4c24d20a02bc2e86c2ad50a34c15e0707732746a04da6140579cc15444d4c286f039b4c24d25105495e73617307369849a41425785c149a4120578142,
  0,
  0x414149c1d1a6420982bcc6c6c62e4e8d369849a4153578a54620af0ba0455de4157469909a41405795c5c5d5aa140982bcc20a0eae2eaec60f10bb09bb8c3aa14c426f039b4c24d251054d5e17076127369849a41435785c549a4120578142,
  0x8282a3838ac1b2c51de66b05024843579049c5c1cda6126905015e5757175766b05026d435789c9c1d9ac130982bcae2e12c1127781c1d826d3218482a0af2b83838ab1a351644ef335826d24202bc4e4610578142,
  0x90a1934415e07570527172766b04da6126905905e07350517031556a84da6126905815e57353715369849a41435795d5d8c1cda61269050d5e0515379766893bcc66d309348c4153579ccd4da61205785d0c9a4120578142,
  0x121051741171560ab49a4143578d40d05024d20992bc2a0a4e8126904c95e175745093bce2cd55a84c15e471763609348260af3aa093ab49a413357814142,
  0x4850d1a20af129a92a34495e354689abc4a264e8111378142,
  0,
  0]

theorem ok2_0 : span 15 table 2 tapes2 0 15 := by
  unfold span
  decide +kernel

theorem ok2 : valid 15 table 2 tapes2 := by
  intro b
  exact slice (b := b.val) ok2_0 (by omega)

def tapes3 : List ℕ := [
  0,
  0,
  0,
  0x8982838383a849a41305794415045414151a812693084416057a0d4228ef23a0b315aa1305790d450dc41d5a8d4093482a82f0a829348240af03a382a849a413057814842,
  0xa89a939a89842335790c8220af019a9a83934984220a09bd2a926d3092bbc92421357a148426af1a83b315aa126905495e15228a1bcaeae8e8ecd261248a425257814558220ef308bb055848ef23a383b0498492290882c4af0390451de476121083bcc606c256a849a41525791c541cc44d20982bc0a4110578842,
  0x49c8a22af13928415e0761076149328a0bc0e81369849a4c20b02bc0ae26d20903bcae0642105798415988d409b4c2a4af1ba2851de610717611b4c24c405781c949a20ef03cab04ca48ef30b1b05188236189495e29914093491de49320abbc06c20ac246a04da6152579850504da6121182bc8e4410578142,
  0x9aaba3092482f018bb8a993a35026d30915415e1557353557070705880d5d84c48426af2b83ab89c4f20e452092bbcaef28915779c415448d3613482a0af1ab1a1b9849148446af21838382c406a6ac10378d484286f139a04d5e03210a1bc0e52a2103780e243431505369849a4140578c49c9a4120578142,
  0,
  0x4dc88242f4aa8449de33082bc52e24920903bceb06492292bbc0a0e2a2a6c31134984220b02bc06ca4a117789544282f139a045de57575737881de49a49257781d5d0a2aef0283ab1026226905415e3535353515056156a851a813093482e0af1a9084d5e57575705410346a04da612693082e0af1a8a82939b4c24d20a02bc4e6610578142,
  0x4849222af13918415e0336893bc2e0e270e6d30903bc82369308480af03b09b49a40ef238a828ab311a8136985495e27368a3bcc20e528110779986d30909015e6157275749376145210ca62af2b83b0c40a2e6126903bc064c131781c14545c1d848d409b4c24d20b9abc2e0e726914178da6126182bc4e4810578142,
  0x4850cc4d44122178150cd49a4c21182bcf24a6d25123bcea42143795d0c5598ad5093482a6af02a3a3ababb349849229094d5e952609abc860acd10779651d82ac257795d5d824d261248a42635795c822aef1cb1055de8521083bcae06c256a849a4153578a54222af18819b09a41305795c9cca4623578142,
  0x12105430515569348260af14ab441de05150515662b5424d20a92bc8eca8ec256a84c15e571715170756a35024d20a9abc26cd14778941c140d588d4093482a0af0bb9a8441de050756a309a414057814142,
  0,
  0,
  0]

theorem ok3_0 : span 15 table 3 tapes3 0 15 := by
  unfold span
  decide +kernel

theorem ok3 : valid 15 table 3 tapes3 := by
  intro b
  exact slice (b := b.val) ok3_0 (by omega)

def tapes4 : List ℕ := [
  0,
  0,
  0,
  0,
  0x40c0c984223178d4d4d51d522a6f0381b09b4c24a6f09b35826d359849041721785c9a24ef09a19b08441305781d858622af0b8c9888646af2ba381849888640af2082c40e2eae2e86860e0b10bab829b4c24aef23838382b3584ad5093482c0af38a8c41de1761053110c8d5e17430707058894149a41205789494da61205780c2,
  0x28e2ac226102bc0e624ec2611277814a51a65217784cda612692c8641605790d0c1e5425044c227781c1c5c55828c411a3bccd609b4ca6124302bd2a86125790c1c24c44220578551d988d409b4c2a4af0490841de970521309348268ef1a8193482486f2cb3451de470766a31046c31185895e0921083bc06424d20923bcc2f2c132923bc92cd147791d828c411b0c4a4af48b093482486f2183a3a3b091a8136985495e472507369848460af21a093b35824632178142,
  0x49cdc9226af1b838aa084dde561b0c44b24a89bc0662066a4ea22a12ad509a4c55e1356a04da612692082e26f0ca4aa0904aef14a8451de15634347361889a4c21105815e03355321081bc0662135791d1c151e203295108bbcea43103791c1c1d1d0e24707092608bbcca6514778dd562a2f01ab5428d4113082c0af239aa1909884d5e4343050388549d1c14da6126905015e31433127369849a4140578142,
  0,
  0x10721890bc86624a2aad14778c4da612692082a82f0193839c83a349a44ef02a3a35026d3113482c0af2382a39b988415e4775330abbc2a8f101a3a3a3a383839ac40e0eca066926923bc0e0a628b107795aa1462049a426057964d620af029a84988415e3535150788d49d1c54da6126905015e53031327369849a4140578142,
  0xa390b308440af21a1a19ac50de66b048c642f12aba083b34505e41369849a4c20a82bcc24d127781d5d055c0d5d988d409b4c24d20b9abc068e0e1242107795c5d5d5e20521083bc066a4d2092bbc4ae6c13292bbcc2cd165795d041d828c411b0c44d20b9abc2e0e8636913bc12c66226102bcae82aeaeaec246a04da6126905cd5e5707476088bbc6d30930c15e31071327369849a4140578142,
  0x81a4a3b0b2aa0da6831a2bbc4a8e0a62c956a849a415257814d49a412057985c4da61247781cd4155d98ad5093482a4af02a3a3ababb349849229094d5e174747575760930924521292bcaeab157785d8cc44b20578d4155d84ad5093482a6af23ab8a9b09a4130578d4d4da61205784c2,
  0,
  0,
  0,
  0]

theorem ok4_0 : span 15 table 4 tapes4 0 15 := by
  unfold span
  decide +kernel

theorem ok4 : valid 15 table 4 tapes4 := by
  intro b
  exact slice (b := b.val) ok4_0 (by omega)

def tapes5 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0x41c0c9c9cdcd44c4c449440b0bc6e6e0ec330928bcd2d212cd60984d0de36984944640578dd8820af0a93b08585e47572721082bc8e83124b08545e592309abc2e86860e860f134b0849de47175105470741880d18282f2b8b8a928383a0c4869246125790d06551a22ef21a0a34da61269308441705790d0d0d0d1d9acc61304daa42f129298b35024d321780c2,
  0x4d5851d0424ef1a98c50de3737431310554c9c9c4cda612692c82a26f309a989a9a9aa3a0c4ae6a6a6aae6a0a0f12cb29288248ef2cbca089648ef34839108248ef1a839348248ef1a82aad54a35123482c4af04b0934824aef3c92851de69218a3bcd244147795d58ab5228d1aa4af238aa18290850de0307050588840d0c1d8504151a81369849a4220b82bc2a86428e0a6d30934964152178842,
  0,
  0x90a18a8293989b4c24d25905485e416124081bc0686ae420eaf10282a1a1a3a1a1a3c492d24d2512bbc92928b41113bcca6e4d2212bbc930a8a42113bc860a6aab5528d448d26905c95e09352690491de63460abbcf2431577a4cd42aef23ababab154a4459b4c244735795c14d5248426af1a839a8ac462066a6a4e268113178551a81369849a4c20b82bca62a26ae2a6d30934964151378142,
  0x909292a193b351a8126a10bc868e8d143781d1a286f2ba3a0b3598c260a34dac42f30829b09a46af1c9cb2cd048ef03a183a0a3b2d1a81369849a41725781524959a8a247792584e5984c21193bc4e52cc4112bbc120acd4212bbc868ecd359a8c86326905c95e51190560a2891de492909461308460ef1ccb9308442ef2392b05084aef2b83b04d66a3218c9a4173579849a20ef14c9b0cd048ef499cb0ccc4aef2babab8ab0d1a81369849a41735791c1c4ce51024ef31a383a35026d361849a41705791c1e44da22af1b4c24430578142,
  0,
  0,
  0,
  0,
  0]

theorem ok5_0 : span 15 table 5 tapes5 0 15 := by
  unfold span
  decide +kernel

theorem ok5 : valid 15 table 5 tapes5 := by
  intro b
  exact slice (b := b.val) ok5_0 (by omega)

def tapes6 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0xa89a9b096426f1a939a81839b4c246af2b5428d22202bc72ea4e4d22104cd5e3529448abbc2a8eca06ac45210d0de0551234d84d22905815e07353535272489abc6a0e0f10a9a9a9ba99a9a82c42a86064c107781d0d0d0c16207074313032690490de294356a0c945e0556a851a8226105815e43074305070546a04da6126905815e4343434346a04da6140578842,
  0,
  0x9081a3a1a4a8c51de56a850244405791c9228ef3192840de29428a3bc0acaa2147791d5881311348a41605791d1d0c0d1c1d6504262f03c40a8e8e862aae2a2b1029aa3a9839a9a8ac4ae06c66915778d55cdd5228ef1aab5428c409349842705781414d4d55cd4545623535355746a04da6140578142,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok6_0 : span 15 table 6 tapes6 0 15 := by
  unfold span
  decide +kernel

theorem ok6 : valid 15 table 6 tapes6 := by
  intro b
  exact slice (b := b.val) ok6_0 (by omega)

theorem cover : covered 15 table := by
  intro a ha
  change a < 7 at ha
  interval_cases a
  · exact ⟨tapes0,ok0⟩
  · exact ⟨tapes1,ok1⟩
  · exact ⟨tapes2,ok2⟩
  · exact ⟨tapes3,ok3⟩
  · exact ⟨tapes4,ok4⟩
  · exact ⟨tapes5,ok5⟩
  · exact ⟨tapes6,ok6⟩

end
end N15

namespace N17
def table : ℕ := 0x2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e0000000000001ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008340000000000000000000000000007b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c0000000000000000000000000000000000000000001ed0000000000001ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082c0000000000000000000000000000000000000000000000000000000007b0000000000000000000000000000734000000000000000000000000000000000000000000000000000000000000000020a0000000000000000000000000000000000000000000000000000000000000000000000001eb0000000000000000000000000000000000000000001cc0000000000001ad000008240000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a800000000000000000000000000000000002080000000000000000000072c0000000000000000000000000006b000000000000000000000000000000000000000000000000001e90000081c00000000000000000000000000000000000000000000000000000000000000001ca0000000000000000000000000002060000000000001ab000007a0000018c0000000000000000000000000000000000000000000000000081400000000000000000000000000072400000000000000000001e7000000000000204000000000000000000006a800000000000000000000000020362c00000000000000000000000000079800809c80000000000000000000080400000000000000000000000000000000000000000000000795a90000000000000000000000000000000000071c000018a00000000000016b0000079000000000000000000000000000000000000000000000000001e3000006a000001c60000000000000000000078800000000000000000001e1000006240000000000000000000000001c55a800000000000000000001a70000000000000000000000000000000000000000001c4000000000000000000000000000188000000000000000001c3698000000000000000000016900000000007094a0000000000000000000070400000000000000000001a50000061c0000000000000000000000000000000000000000000000000000001a45a000000000000000000000000000052400001860000000000001a30000000000000000000000000000000000068800000000000000000685670000061400000000000000000000000000000000001480000000000001290000000000001840000000000000000000059800000000000000000000000000060c00000000000000000000000000051c0000182000000000000165001814a00000000000000000000000000000000000000000000000000000000005900000146000000000000000000000000000000000000000058d270000000000001080000000000000000016251400000000000000000001610000000000000000000000000000000000049800001440000000000000000000041c00000000000000000000000000050c00000000000000000001250000000000001420000000000000000000050400001060000000000000e70000049000000000000000000000000000000000000000000000000001230000041400000000000000000000000012239800000000000000000001210000000000001040000000000000000000000000000000000000000000e50000040c00000c60000000000000000000000000001020000000000000000010139000000000000000000000000000031400000000000000000000e30000000000000000000000000000000000038800000c40000000000384a50000000000000000000000000000000000030c00000000000000000000000000029000000c20000000000000000000030400000000000000000000a30000000000000840000000000000000000028800000000000000000000a10000020c0000000000000000000000000000000000082000000000000063000002040000000000000000000000000001880000000000000000000061000000000000042000000000000000000001040000000000000000000021000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
section

theorem grid : gridOK 17 := by
  unfold gridOK
  decide +kernel

theorem checked : tableOK 17 table := by
  unfold tableOK includes
  decide +kernel

def tapes0 : List ℕ := [
  0,
  0x2622a0a0a2a620a0a0a0a0aa20e0ee20eeb71aa4da67515784,
  0x82a04485e,
  0x105073750904815e60988885e,
  0x51c9c849e4520992bc0a0a8227904c85e,
  0x22a0e4e4e0e0ee1379849e415057814159ea227905085e,
  0xb99381cba3c5cde2707379849e4d21905815e15252525056123cde6127905885e,
  0x41c5d5d1d94dd1e81379849e4162579c48620af028282b88de6127905485e,
  0,
  0xabab8b83b2849bc41de57a851e8127929895e15057121882bc0a0a0aee47a04de6127905c85e,
  0x4dcdc5ce5a51e812377854de612791c82a6af23914415e254722082bc4a4a4ace57a851e8137985c85e,
  0x20a4a4a0a424610578541494141414162,
  0x8a829b918415e25213707279148266af3bdc2cf60a39485e,
  0x105151515153723882bc6e4710578141414d4162,
  0x414d4545454d4d414141414162,
  0x121,
  0]

theorem ok0_0 : span 17 table 0 tapes0 0 17 := by
  unfold span
  decide +kernel

theorem ok0 : valid 17 table 0 tapes0 := by
  intro b
  exact slice (b := b.val) ok0_0 (by omega)

def tapes1 : List ℕ := [
  0,
  0x4c4c4c4c4c4c4c414c4c40c944,
  0x24a624aa6ce1057814149494941414d42,
  0x1034121094885e,
  0x20e2510578950494862e13889085e,
  0xb8b0ab8b8522232578950414882e14889085e,
  0x83b18b84444af1292a9938505e2505228b85a2b11889885e,
  0x93848a441de4747511b8522740579054c94282f02829185c2d11889485e,
  0,
  0x117071688c815e05432508abc6a0a0a824e170b4582411889cc5e,
  0x93a390c5a40af2b8ba38b8b85a2311212bc6aae451257894d4d4d51c49168b056251208e0c5e,
  0x13535355777082bcae441257904d4d4141414142,
  0xb0b18b84444af1a9aa09a92c5429138994c5e,
  0x414948c22af0ba08505e05050777082bc4aae1057815041414942,
  0x26a82820a0a0a86ae1137814141504142,
  0x1211327108885e,
  0]

theorem ok1_0 : span 17 table 1 tapes1 0 17 := by
  unfold span
  decide +kernel

theorem ok1 : valid 17 table 1 tapes1 := by
  intro b
  exact slice (b := b.val) ok1_0 (by omega)

def tapes2 : List ℕ := [
  0,
  0,
  0x1314347889bc2aa26f30918bc6a0a8332102bc6a6a2a0a8f409bcc2826f29a3c415e5347882bcaecf1057814840c842,
  0x14713081bcc624131791cc415822f10981bc060a4e4610578140d024f221045e2d11886085e,
  0x414555c9e4120579851c145415c5e40dda6f263795dde2c6f09b3d86c1379849e4b25106455e0561056183330a0bc0ac1379849e4320b02bc0aaecaa20ac1379849e41525794584a4cc282f02b3c9e4320a02bca2c30266141789d9e4f21905015e57276107379849e4142578158c9d824f20982bc0e0e4f20902bc0a4110578142,
  0x44dd65dde4123578d220af238aa3ab83b851e8137985495e37318a8bcf26310579c41c0e5654de61207781d9ec1379849e4a20b8abc868eae0a8f409bcc284af2b82ab83a3d026f30a12bc8e8e4ec64eef379849e4150578d4d55c151e8137985095e712737984815e4705574747a04de614257814142,
  0x89a9828ab8a3d026f27a02bc8e8ee24a4a8f40929bcef7093c9484af0383ab990415e099547a048dde77b85424a4257a5ca49e4124779041c1d5da595086c27579850228ef23a11026f3093c9a4320c12bca22e0a132a8f4091bbcef709849484af289ab2a4a3d024c6f3bdc24a325781cd4d49d5d1e81379849ea0af239384c2a3d0244ef3bdc24a32579450d6524de6122779dee125192bc4e6410578142,
  0x9884839308844ef24b1a04ca46ef19c9440af38b0839a90c40de47474941883bc0e0e0f1288293c51de516942081bc0ec20acf419bcc66127905c15e6941883bc8e0ec20ac23636ac52114bc871757a04c228ef02abd428f379849e4d221064c5e7161074351174307050588249a2a6f1a9a9a93abd1e8137985415e61220a1bc8e6a6ac2c2a667107795ea147a04de4f26b98bca2128e8f26913bc8e43127791d8425d59ec1247791c1cde6c321849e4c22106015e61050707379849e41405781c149e4120578142,
  0,
  0x4150d0d8d8d5ea147a05015e3541073521881bc0e0eaeae0e0f12b8490455de1779792790489de15130767a0cde6d3093c82e0af1293450de573505073559593798481de91378abbc86af50a3cde61279348841921789c9420af2b838aabd428f40a02bc4e4a105795c1c555ea147a05015e09268a1bcae2e0e0eaf50a3d0261505785c9cd49cde6127905015e17070707379849e41405789c9cce4620578c42,
  0x485959425dee12499abc64105795d5d94251e81243781ddee1251050d5e57158346882bc0b2a8f40921bcef70abc9486af03ab83838b8cb29bcc840ef1ca3c55de4747a04de6127934884182178d4d415d6551e8123779dee1379290d5e1717750947a0490de77b849466af2bab8b9383a3d026f30905415e0715754947a0489de77b849466af1a9ac8a49bcc24caf3bdc24a33579841c9e4120578142,
  0x484155c1454151dde8f409bcc2a6af0491040de63051541076941893bccf60a3d026f30929d05e3515054747a04de6143578151d5d1d1e81379850d5e1757576327709bcc24f20a82bcaeae0a8e8f409bcc286af20939bcc240af1a8aaba3a3d026f30a1abc4e6910578d42,
  0x242864f105781644649e41243781c14940dc66f263791dde2c6f03b3d9ac12792c9441741796488206f3281839b99055de3167b049e4d21905885e0922083bcae2a0a2ecf379849e4153578141c5414258224ef03abcde612791882c6af2b83938b83b04de6127905415e57271707379849e4143578c48820ef0293b3c9e41305781c54de61205794c1c9e4120578142,
  0x22a0a2ec2e1157781585c283279050d5e3705695689bbc2aaf279288282af328a82a3a3d024f20a12bc0e2a0af2c1117781d1e812791882a4af0282848dab0425e47a048c68ef13bbd9aa13057995951c149dc28f4093c82a0af03938cbbc49de77abc8c60af2b8383a0c9e413357814142,
  0x484951e20af0b98444de418a1bcc66e8336120bc0f2e8f4092bbccd135795c15c6af2437a458222ef02b8d5e46af0b9b049de668a1bc4e4e8336109bc264e8111378c42,
  0,
  0]

theorem ok2_0 : span 17 table 2 tapes2 0 14 := by
  unfold span
  decide +kernel

theorem ok2_14 : span 17 table 2 tapes2 14 3 := by
  unfold span
  decide +kernel

theorem ok2 : valid 17 table 2 tapes2 := by
  intro b
  by_cases h14 : b.val < 14
  · exact slice (b := b.val) ok2_0 (by omega)
  exact slice (b := b.val) ok2_14 (by omega)

def tapes3 : List ℕ := [
  0,
  0,
  0,
  0x44c14145415424f20982bc264e147789d9e20ef28838a82b85448f4093c82c0af23a382a88382bbd42822791082c0af41914545e61055793c8260af2c93851de51055793c8260af28a882bbc9e41305791dc220af03a382a849e413057814842,
  0x16322882bc2641105791e5d422a2f238183b04dc6227905495e411565508a3bc0e0e0ec137988c24f20b02bc823206e127903bcc6c114778541d258228ef03b04dc62279388841725785d1c9d4228ef03a883b3cde623093c82c0af0bb0a383a883b3cde623093c82c0af23a4b0440de41510537988c24f20a82bc8e12af147791c9c951d826e311849c44625790c941c9c4220982bc0a4110578842,
  0x89819bc4d5e26082bc0e6a6a066a0a81379849e4e20b02bc2a0ec20e0a2e0a8f409bcc46127905c15e613722883bc8f0a4a6425930bc8e8e820a820b113849bc49de1707610777b899ec137985815e4747074763030777a3d026f3093c82e82f238398441de4707710570a08de6127905815e61054705379849e41405791d051cde6121182bc4e4410578142,
  0x2266a4e2eef13779426425982bc0ecaa120913bc12926f24903bc6a0e424b16178d494ca20ef03bb95c8f409bcc24e20c02bcc26e421177a4c8426af14928545e292109abcf24410779d4c4282f03a082c4c2c242324e2112bbc524b15179d49c2a2f04baa088e486f13988505e41050588d45c9c2c2f2c93845de792209abc724413579e48820ef2490841de410707898488286f2490841de952708bbd224e6f30903bd2644143781d5ea147a08de61605790c1c248220ef2182a3d026227905415e93210a1bc4242103798484286f20a0a3d026f30909415e43413505379849e4140578c41c9e4120578142,
  0x2068e6223909bc0a8112778150224ef1949440af2392c525e49431ac89de3565310a0bc6a6a9266107799caf509bcc24e60579c584a4942c2f149084d5e292109abc0ee2d26e24901bc0e0e83138b0a3bc94b29acc4443477824a49c4c215791d1d05041624707832209abc32124f20923bc5241107799ec157a88dca0af3a91050de4747074757a851e8131282bc868e828e828ea147a04de6121302bc4a421437994c4282f238998449de6523083bc0e8e8302d2d2d28f409bcc288ef2bd428f47209026f30926495e43411727379849e41405789c9cca4620578142,
  0,
  0x55d5cca4921578150d5c5495c4de61227795ea13798498a6af488482849bcc24f20a13bc8686862a0ec257a84de6127302bc0ec3064a11778a484286f1c819909c4aef038b90850de07070788165488206f2bbc91040de534b5109bbc2e8235910d5de1557571515895c1c64249e41247795cc49e2aef33d82ae50989415e03572711890de57570759294790481de57a851e8137282bc4e2ece22920bc6a6aae2ac6a1117795e8f409bcc24e60579c5e4c449205785c8426af2b84acb3cd440ef2b9a841de075715577979509bcc260ef2bd428f47209026f309264d5e35150527379849e41405784c1c9e41205784c2,
  0x484954d1e81257788e20af2bcba893c8244ef028493c8244ef0a82b0ab9b8c444ef3bddce27093c92c0af0bcba08415e5751082bcca4a141781d5cdc4621779e48820ef14988455e070743881414948e20af3191040de575757575757898d5cdc4623578a55de5251e812610518de7965794093c986c6f2babb2b2b0bbdc26f35778dcde2aef3bddce270a049842741795c8826af2bbca9bbc8844ef2babababd428e409bcc2c0af1a9a9490441de050747a04dc4f20a82bcae0eaeae12e1141791e81379849ca0af1a9a8b939bcc24f20a02bc4e49105784c2,
  0x2420a064f20902bc066f127795c1c4dde2aef208de4e21202bc0a2a0ac6471077854141d1e81379b8c24f20b82bc0ac20a4e4e6e22903bcaeae2a2aaeaf12bc884bdb0445de479bcc246457795d5d5d5d5ddce167b04de6160578d40d5c85e49c44203795e555c9c44235795d5d5c1e23507272790491de5757056177a38de6127905815e57157120883bc0aae8f409b89e4150578d4d4dcd420ef1bcc24e305784c1c9e41205784c2,
  0x485e5de2aef028abbc55de3513c8a60af0292ab93c9c4230578849c20ef32988455e05154131708a1bc52c1157781d9ea1379849e4e21106015e57570707052150883bc72a1147785c5582a1371889e4e261088324af13ab93b4b8894482f2bb08abbdc2cf6093c82c0af31bc93829bcca4f20a2bbcaea645131795d1c545c1d9cc157a84de6127906015e07172790481de57151707571bcc24f20a82bc324e157795ca48420ef1b90841de6115272767b055ea1379849e4183579a54228ef0b819b89e41305784c1c9e4120578142,
  0x484150c14555e4f20982bcca0e4f16579e54420af0a8283bbd5c8f4093c82c0af2bbc910415e63155793c85de1505651550a3d04812793082e4af32ab8283abd424f20a02bc4ec6cf6091bbccaae2e2aee57a851e815057854a65c984425779d48820af0a8b83b859c8f4093c82c0af2bacb89308248ef12838281bbd5c8f4093c82c0af0b8ba8441de050757a389e414057815042,
  0,
  0,
  0]

theorem ok3_0 : span 17 table 3 tapes3 0 11 := by
  unfold span
  decide +kernel

theorem ok3_11 : span 17 table 3 tapes3 11 6 := by
  unfold span
  decide +kernel

theorem ok3 : valid 17 table 3 tapes3 := by
  intro b
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok3_0 (by omega)
  exact slice (b := b.val) ok3_11 (by omega)

def tapes4 : List ℕ := [
  0,
  0,
  0,
  0,
  0x286424e21109bcc226e1143781d044cde6d3093c82a26f0a98b84964aef09839b884413057895849c4223578248420ef0481848a9bcc24f20a1abceac1127785424de26af02b3d82ae3713c9a41705789d0585cd9a2c6f31829bcc24f2710882c0af0a94ab8585e29228a1bcd246117795d5d4445217784c9c9c4224179a48c20af038382c4d24611778a55c2c2f038a82b3c49de4305679bcc24f2710882e0af409394839bcc24f20a13bcc242143781e0d8424ef20b095ea137985415e4317071507379849e41443790d04541582a2379849e416057854149e41205789494de6120578842,
  0x2a6e2131795c54d40c4e4584de6124379c28f409bcc24661378d4944cde61257785c26dcd624af23d02463357815e415824f24778d5deee71384ce6160578d5e58cdde5c22aef3b51e812522bbcae0a324f2092bbc6a6aaecf673051c6f30935c15e355143092109abc868686868e0b11aa8aba39caba088a42ef02a3838382c486a2ae8e8e0a8e0eae0b11a9a9a9a9aa38490841de353535891e559e286f4bb4b3cd2486f21a39849c4d21909415e470507379848460af1081829849e4130578842,
  0x26a86428d27108c15e35353577b849e626f349aa945a5e49429a8966a2f1b90449de35351535713089abc8eee5723d026f3092c8300af3aabab9ca851e8131a23bc126e2eca6f3093c8286af1a9a9a829a81bb95c8f409bcc24d20c02bcc20a4a4d21103bc865242135791d1d1c1504d624729228a1bc8e324313578e48626af2383a3839ac486c643143791c6486286f239490c41de07070743894c84286f03a89393c8248ef49a084d5e07430357a85046f3093c82e0af21a1a3a181a3d026227905415e27274305379849e41405789495dee122178142,
  0x1134103353535073135071388152524de6525193bc6a0e2a6aaece57a84de6125b02bc12aeeae66f3093c828aef1ab89b8415e573557672bd426f30935815e35474757132109abc8e8e8e826b11aaba3aba3a38383a082c4ae326f149791424ef0c984525e43093bcf20a4f149795eaa2277a44249e412477824822aef029045e5e7966abc89de797961abc89de4757ab5468d419b4d46631c82bcaeca6327123bc8e8e8e8e8eaf50a3d026f31302bc8e0e8e0e8e8f409bcc242505791c9d5c14de6127905015e31030305379849e4140578142,
  0,
  0xab81a3b089a4b31578140c5d051d1cc51cc40e291094790489de4757051547612bd426f3092d815e2140894bc2e0ac2c2a3379849e41527785cc420af03a38aa3b095ea1379849ac0af23a3a3a3b2ab9b8c646af23aba3a3abc40a8e8e8e8e8e0e0e2a6b102a3a3a3a3a383838a9ac42ee2632712bbc0eae0ec652af56913bc2aaf50a3d026e30b02bc6a6a6a2aae8910979d5e546813519abc8f409bcc24e50578d49c1454de6127905015e35031327379849e41405784c2,
  0x4c486242f129298bbdc241321780d0c141dde2aef02aba3d026f3113c82c0af03b0b2c09b4595e194793c9a4721a93bc6ecaae6327904d5de430705074343712891e81379849e4d805790d5c15cc84286f2babab9aababc4865245105795c6486286f2b90c50de575757575788d55d5c648626af2bab90c4d5e0707073589248426af2b848c90909bcc24f20a03bcaeae6a6aaf50a38de6127905c15e353579050376a3c9e64ef1aaba3d026e27905415e35273535379849e4140578d4d5dee1213784c2,
  0x90828a818281a3d026f27905415e0515054747379849e4e20a82bc8e8e8ed2d2863712bbc260a8f40903bc6f27134864250578151cd48484286f1a9a9a9a8a9ac40a8e8e8e0a8e8eae2a07102a3aba382b2baa388a486f23ab8a9ac46a868686aeae1242135790d5cd6207352790481de35150503471bcc24f20a82bc6a4e8e6f30938c15e13031327379849e41405784c2,
  0x4849454140cde6127905085e055727904815e4347711769050567b04da4f20aabbcc6cf12778151c0d9ec1511889e4d20b82bc8f16c116379c6286f14a8441de15054719678abbc866f37188c24f2690c8300af028c90c415e474727575711485de474757155788151cc51d1c1c24dc43207791d5c555e257575757932957a84da672790589de2773271088d5e075715672bd426f30a82bcc22e4e21103bc0e2ef20e0acf6098c9e41557780c54155d9eae379849e4160578ddc228ef208a9b89e4130578d41cde6120578142,
  0,
  0,
  0,
  0]

theorem ok4_0 : span 17 table 4 tapes4 0 12 := by
  unfold span
  decide +kernel

theorem ok4_12 : span 17 table 4 tapes4 12 5 := by
  unfold span
  decide +kernel

theorem ok4 : valid 17 table 4 tapes4 := by
  intro b
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok4_0 (by omega)
  exact slice (b := b.val) ok4_12 (by omega)

def tapes5 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0x135277111c8c5e15071505353515637798489de67b051e813798486e26f0a8ab1938455e252531130855e0775311308d5e2175311308d5e4933082bc6a4410578141621775757575590977b84c24d2310d89de0721752975379849a4342778dc9c24ef03bababab4a3d026f30a13bccf673051c6f30929c15e43757547130855e6965172732084bc2a6f3093c8641535790dd4dc0c54959ec13798498a86f1092a388640ef219ba24465e05757723d026aef3859ece60a38de6126402bc0e42d28e21903bceae2117785ce44d044421778948420ef03838382c40a4214379a5a5a49d9ec13798509de170721134710c81de274377b899ec1379849ee0af219bb0c49de43174343070707058985849e4120779c50424ef21a082a08de6127905415e152507053793c8441405789c94de6120578842,
  0x262064e4eee571309482af1a9883a081b4a3d0248ef3bdc2a12791d44de13154715472175311308d5e474747058895a4851e81279a3bc2eea52f28f409a89e88ef10949388e42ef03a093849de05097569090757a85046f30aa3bc86ee5723d026f309288300af04ab9ca045a5e47a048868ef02b2dc934864d2f20c093c824d2f04a3d188440a23bc86ca62135799504286f23a3ba84848483a851e6f311854d5e772b91e81379849e4c805784d042c2f1490a388446af239b9b98888486f1bc99888842ef2383818382c486264214378949c22ef03819889c48ef238490841de07070743890dc54624ef21a1a1a183838382c4860e8e8e0a8f409889e41505790c0c54141d1e813798484a0af0aa181b2a8450de77b849e4742178842,
  0xa390aba88dc47305781c1c54d49524dcde6a3099bbc0aae6f3092bbcaf509bcc24c25312bc0e2a0e0e8eae8e8e8e8f1049c84abd426f347780c1d5c1dcda4de61257799caf509bcc24a6057815e5955ea1309a3bc0e8e8686aece57a84de6126302bc868e0e0e0e0e0e0e06831038383909093c8248ef0990455de075767b055ea2371849ee0af21a3a3a1a3a1a1a3a382c48e0e86060e8f409bcc2425057904541d0d1d0c141c1416243430327379849e4140578142,
  0,
  0x20a860a4f147781c140cde6d3093c82a82f208381a3a3a3aba3a3abc43212af50923bc8eae0e0ec62e6f30923bcc257a84de6125302bcf212af50923bc8eae8e8e8ec257a84de6126302bc8e0e0e0e0e0e0e0e06af1038382a893c8248ef03a3ab82b3d82ae509bcc44f70578155d1d1d1c1c1c1c1c562073727093bc0e060ee2af30923bc8f409bcc24e50578141c1d1d5d1c1c0c5456235151327379849e4140578142,
  0x4dc848e42241791c5414141d051e8124779dee15793c8ea42f23a382b9a8844de05473541081bc8f409bcc24f27105c15e076547a0491de07092947a04cc68ef02989388440af0382898283ab9bcc248ef389448f409bcc24f25402bccaca92f2af5092bbc8f40910d1de758141279049a5e393970904925e7547a31088144778d51d1dd50420ef23a3b89448f409bcc24c20c02bc0a8e8e8ecaae6e2211abc8eca6e6e2211abc8eae44135784d1c20ef446a2642135791d1d1c248426af0383839ac40a8e6a6a6a6a6a0e0e8f11a83b890451de471547a04dc4f20a82bc6a0e6a2a2681131791e81379849ca0af1a9389b4abc4d5e77b849e47413784c2,
  0x1212547678a1bc2e0aa26f369849e41505780d1d1c54151c951e81371849e4e20b82bc8eae0a8e26ef1577854de6127938844160578d41dd5d4de6123578d595d49e4125778d4d51ddecf61305046f30932015e0547070761752710881de471703035789d415d51e6f309a3bcaeea8e2210bbc0e2e0e8e0aee70b3d826f3093dc15e05473547353535474715881c1c5dde4f209a3bc6a6a0a2a8e379849e4150578d5d5d51e8123578545cde61257791de5a505024e2119abcef77389c26650578d4d4de61205784c2,
  0,
  0,
  0,
  0,
  0]

theorem ok5_0 : span 17 table 5 tapes5 0 11 := by
  unfold span
  decide +kernel

theorem ok5_11 : span 17 table 5 tapes5 11 6 := by
  unfold span
  decide +kernel

theorem ok5 : valid 17 table 5 tapes5 := by
  intro b
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok5_0 (by omega)
  exact slice (b := b.val) ok5_11 (by omega)

def tapes6 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0x2266a6a6aef70a04c4de35153515350735070505890cd4d4d4d4dc9c286f1a8283a1c412f212ea2e068f409bcc24f20b1abcea12ca2e1281379849e4153578d41cd4d4d425d5d5dee140993bcee5723d026f3093c9300af04ba84bcbc9bc425e0957a851e812210d90de05370513478a4bc2a6f3093c864154378d5a48820af1a9a9abababaa04de6133579dcae47a04de612792e015e4343212708bbc864a4a0e0e0e0b12183838383a1b883818484829b8c44e2690c84c0af21a082c4860e62424f20921bc860e0e0aaf50a08de6127905c15e43070720893bc860a8f409889e4150578950ddee122178842,
  0x414d41c0c1d5c1414de61257795ea13798496496257854d4d4d4d55c1c1c1c162573535353547073507478825d5d41cde61279050d5e3579713713880de350779793798495de672bd426f30925815e096b460b9bc326d119795eab52993bc6a8e6a82aece57a84de6125b02bc6a0e8e862a0e8e0e0e0b121a18383838183818382c40e068e0e0e8eaf50a3d026f31302bc0e8e06860a82a147a04de6121302bc0a2a0a060aa1379849e4150578842,
  0,
  0x121050305154705513798491de57a84de61259258d5e0505070747474307071789041c1c1d0c1c1d1c1d5e21965656161479bcc24f20aabbc0e0e0e860ed26f30923bcc257a84de6124b02bc2a12d2af50910d1de0707070747612bd426f3092d815e053547073507073535158814d4d55c84c44e231781cd41cd4d4d620707353515578a3bc6aaf50a3d026e30b02bc0e6a6a6a6a2681131795e8f409bcc24e60578c4c40cd40cd55e8f409bcc243605784c2,
  0x12125252577b851e642f03a382a3898281a0440de0747a04de6e3093c844180578141c141c1c1c1c1d5cd620709635209bbc8f4090cd1de0919093093c826aef2383a383838b9bcc248ef23b89448f409bcc24920c02bcf2f2928f4090cd1de6565093793c826aef03a183a1a3abb89448f409bcc24b20c02bc0a6a8e6a6a6a0e6a6aaf1029a9a9a9a9a839a9a9ac46aaecaf2ef7092bbc6a6a8e2aaf50a38de6127905c15e35357120881bc0a6a8f409b89e4150578d455dee1213784c2,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok6_0 : span 17 table 6 tapes6 0 17 := by
  unfold span
  decide +kernel

theorem ok6 : valid 17 table 6 tapes6 := by
  intro b
  exact slice (b := b.val) ok6_0 (by omega)

def tapes7 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x899a9a9a9a9aabd1e8137985415e35273108bbc6a0eae8125113bc82624f2091abc0aca42d2aecacf60abd426e3231abccf60abd446e22b02bc2a6a6a6a6af24d13579c55d94dc4d22982bc6206e26d31938c15e350588d4d4d4d4d41e85062e2f05990595e797162228dc4d44178d41d06205070947379849e4143578d5a58420af039090c415e672bd426f30a82bc2a6e8e1077884dc20ef218ab182a94844a2f21a19290c415e05892484286f03c3a0c595e59320b2bc12f2cc431b89a84ef3482b0b09bcc24f20a21bc126ecac147a04c1de079765415773608abbc0ecf609bcd86630b21bccf60abd446e30935c15e15070313213698c9c64ef03838383838382c4860e0e0e620e4f20903bc2aaf50a3d026227b02bc4e4e0a864eaf47a04de6150578842,
  0,
  0x4841c1d0c140d426f3093c82a0af01a381a893c8248ef2b8c84b3d024aef32abb3d024aef33d82ae509888ac0af0283838181a3a1a3a18ac48e0e060e0e0e0e0e8e8713084838b9bc5e5e57a849e43447780d0d1d1d84af509bcc2a0af02b890c415e4747311535350335895c0c1c1c851e4f209a3bc6a6aaeaec6c6a137984c1de67b055ca1379889ae0af029a9a83a3819a9a9a8ac40e6a6a6a0e06cf40923bc0aaf50a3d026e27b02bc6a6a6a6a6aa147a04de61505784c2,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok7_0 : span 17 table 7 tapes7 0 17 := by
  unfold span
  decide +kernel

theorem ok7 : valid 17 table 7 tapes7 := by
  intro b
  exact slice (b := b.val) ok7_0 (by omega)

theorem cover : covered 17 table := by
  intro a ha
  change a < 8 at ha
  interval_cases a
  · exact ⟨tapes0,ok0⟩
  · exact ⟨tapes1,ok1⟩
  · exact ⟨tapes2,ok2⟩
  · exact ⟨tapes3,ok3⟩
  · exact ⟨tapes4,ok4⟩
  · exact ⟨tapes5,ok5⟩
  · exact ⟨tapes6,ok6⟩
  · exact ⟨tapes7,ok7⟩

end
end N17

namespace N19
def table : ℕ := 0x2520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002500000000000002310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093c0000000000000000000000000008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e00000000000000000000000000000000000000000022f000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009340000000000000000000000000000000000000000000000000000000008b800000000000000000000000000083c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00000000000000000000000000000000000000000000000000000000000000000000000022d00000000000000000000000000000000000000000020e0000000000001ef0000000000000000000000000000000000092c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b0000000000000000000000000000000000000000000000000000000000834000024a000000000000000000007b8000000000000000000000000000000000000000000000000000000000000000000000000000000022b00000000000000000000000000000000000924000000000000000000000000000000000020c0000000000000000000000000000000000000000001ed0000000000001ce000000000000000000008a800002480000000000000000000000000000000000000000000000000000000000000000000000000000000082c00000000000000000000000000091c0000000000000000000229000007b0000000000000000000000000000734000000000000000000000000000000000024600000000000000000000000000020a000000000000000000008a000000000000000000000000000091400000000000000000001eb0000000000000000000000000000000000000000911cc000000000089dad0000082400000000000000000000000000090c0000000000000000000000000000000000242000000000000000906267a800000000000000000000000000000000002080000000000000000000072c0000000000000000000225000006b000000000000000000000000000000000000000000000000001e90022481c00000000000000000000000000000000000000000000000002230000000000001ca0000000000000000000088800002060000000000885ab000007a0000018c0000000000000000000000000000000000000000000000000081400000000000000000000000000072400000000000000000001e7000000000000204000000000000000000006a800000000000000000000000020362c00000000000000000000000000079800809c80000000000000000000080400000000000000000000000000000000000000000000000795a90000000000000000000000000000000000071c000018a00000000000016b0000079000000000000000000000000000000000000000000000000001e3000006a000001c60000000000000000000078800000000000000000001e1000006240000000000000000000000001c55a800000000000000000001a70000000000000000000000000000000000000000001c4000000000000000000000000000188000000000000000001c3698000000000000000000016900000000007094a0000000000000000000070400000000000000000001a50000061c0000000000000000000000000000000000000000000000000000001a45a000000000000000000000000000052400001860000000000001a30000000000000000000000000000000000068800000000000000000685670000061400000000000000000000000000000000001480000000000001290000000000001840000000000000000000059800000000000000000000000000060c00000000000000000000000000051c0000182000000000000165001814a00000000000000000000000000000000000000000000000000000000005900000146000000000000000000000000000000000000000058d270000000000001080000000000000000016251400000000000000000001610000000000000000000000000000000000049800001440000000000000000000041c00000000000000000000000000050c00000000000000000001250000000000001420000000000000000000050400001060000000000000e70000049000000000000000000000000000000000000000000000000001230000041400000000000000000000000012239800000000000000000001210000000000001040000000000000000000000000000000000000000000e50000040c00000c60000000000000000000000000001020000000000000000010139000000000000000000000000000031400000000000000000000e30000000000000000000000000000000000038800000c40000000000384a50000000000000000000000000000000000030c00000000000000000000000000029000000c20000000000000000000030400000000000000000000a30000000000000840000000000000000000028800000000000000000000a10000020c0000000000000000000000000000000000082000000000000063000002040000000000000000000000000001880000000000000000000061000000000000042000000000000000000001040000000000000000000021000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
section

theorem grid : gridOK 19 := by
  unfold gridOK
  decide +kernel

theorem checked : tableOK 19 table := by
  unfold tableOK includes
  decide +kernel

def tapes0 : List ℕ := [
  0,
  0x131151515051531050515050515717171717171077171517117184,
  0x82a04485e,
  0x83988495e070750904815e60988885e,
  0x4149c1c1d825120982bc0e831417816028228905085e,
  0x22a0e4e4eea0ee138984a24150578541622a228905085e,
  0x49e1c8222ef54b84425e8793429448260ef03c9910585e0707073922883bc2e12527130903bcb15828942914820902702712ac15e2507610717170707809c4c2512790c82e0af0a828b938455e0507072781ac08464af1b9b8b9b9b8b83b492c4dde07070707881c8620af0a83ba9c4c244af02c0da2c258a852281389a0c2512110740de,
  0x8b939b8b83b89b9bb0ac5228138984a24f21906415e270717071737270748a04e2612893c86418057854141dc424af03910415e150515057838962a148a04e2612890680de,
  0x28e8e2a8e2e0e91409c4c25120b12bc4a4a2a0a2a0b0248a04e26128905c85e,
  0,
  0x157474707752909779c491de58a8522812892d895e8532883bc6ef025912bc4a4a4aaf101257895d62024af02c4162a148a04e26128906485e,
  0x20eef141785de024af4ac39408442ef0b83c0cd044305785c9a22af02bc0495e1717819a0815e632508abc4e4810578141de024af03914415e0722082bc8e4310578162,
  0x11515172708abcae4d11579955c5d5d5d8c5c5c5dc45c9c4212588abc2a0a4e4b1057814141414162,
  0x147795188bbcf02590abc4a0eb01257894dc9cddd495c2713094482a0af44602f170ac1485e,
  0x8a83a4050de151507480a1bc2f0e92502110bbc0f033411cc15e15050723882bcca4610578141414162,
  0x11515172708abc2a4a2e4b115798c9422af1292838bba9a09a42305781494d4162,
  0x22a4a4a6e4311578945cd626af13928455e252525253721882bcea4310578162,
  0x45454541606f03412d00de,
  0]

theorem ok0_0 : span 19 table 0 tapes0 0 19 := by
  unfold span
  decide +kernel

theorem ok0 : valid 19 table 0 tapes0 := by
  intro b
  exact slice (b := b.val) ok0_0 (by omega)

def tapes1 : List ℕ := [
  0,
  0x989883ac040de410778081bc2ec2131781414141414140c544,
  0x24a4a4a4a8e2ef2c21057a04c333992bca3101057814949494941414942,
  0x1034121094885e,
  0x10712882bc4a0e431257894863013889085e,
  0x20eae3011112bc4a0a4418088c85e,
  0x494dcd620af0292cb93449de3589bbce210579041d444a2417814158c8420af1b8490841de61078119c864240578141414142,
  0x195091788c91de0747612310c5e23405781d1d1ce54420ef2383a3b083988602f170b44a241188a495e8514093bc0e8e8ec2c28ea2180b4542812891c15e2505079551093bc0e8225118c95e57380a0bc0a0a0a0a8225118602f170b44a241188ac0de,
  0x41d841d8c602f11889095e416323892bc0e8e6225112bc4a0a0a47180bc5c2411889c85e,
  0,
  0x24a0a6517121bc82322f16131bc132a2f1692bbc2e2e868f3599c582b14312bc2a06501357814a026af1a9a9a9a82940602f170b44a241188a4c5e,
  0x26a6ec26627102bcd24616579e51e26ef408ce40af1c91c55de574181308a062af32939bc0984503157894942aef40918595e3781308a062af1ba404d5e0528082bcaf0210578dc1d204a23578141414142,
  0xa082829b8bc4084482f3a9284a5e3589bbc4a4516578ddc4a22818abc82cab025120bc0a0a6e501057814141414142,
  0x2aeaec2aeaeae2f170b44a2411b1abcd26b157799595955de02d150a04aa6af2bb2c409846af1bb40415e353588130562a1409d8c5e,
  0x13505170728108815e57810a0bc0aca431657a2020af02828b8ab1b0c4144622820abc6e7010578141414142,
  0x1050505353761082bc0a6a6a6a6ed01057904d414942,
  0x1353535351507712bc8d5e4781082bc6a6a6a6a6a827010578d4d42,
  0x50d04e022af2b90c40de033513813bcce502510980de,
  0]

theorem ok1_0 : span 19 table 1 tapes1 0 19 := by
  unfold span
  decide +kernel

theorem ok1 : valid 19 table 1 tapes1 := by
  intro b
  exact slice (b := b.val) ok1_0 (by omega)

def tapes2 : List ℕ := [
  0,
  0,
  0x282f29113578dc22af29b04415e7380882bc0e0a0e0e2e0eb142103bd1180bc5c2c35417854141c16230168b05015e1548882bca29110579cc14e261205781c14e2612057814840c842,
  0x28e26103795d1e206f238382b046221303780cc54cdda24422578140d025122104622f11886085e,
  0x226a60e0ed128904c4de1583360a0bc265121904c15e4761470560944864140578154595cc9e02713094482a4af3a920545e510505635930882bc4f1158a84c25121905c15e43615930883bc4ed12890c8280af32998545e51472768944864140578d49d8d24c2286f139c4c25121905415e4727070738984a241425791d8c9d825120982bc0e0e5120902bc0a4110578142,
  0x1212788abcae2a0e92911477a227128911095e1507150538984a24140579441dc5958224ef029c4c25122105415e415779250abbcc2ae0a0e0f0170a0ce263309448304af13a1ab82ab83bc5c291409c4c2c0af23a3a3b993a0ce26128905495e09308a3bc8e0ee60e8338984a24152579449d8d1c9ce2612891082a0af23a882b882a0ce26128905495e512738984815e5747610738984a2414057814142,
  0x9093c455e273738910895e5107716970893bc0e71309448a41505791c9c1dcd8d02713094482a0af03848bb194c04a24320a23bc2e0ee32af3014512bbc52528135120bc4f01421c4c2512790c8304af13b492840de370773692951a8491de2788c04e2612891482e0af23a3a3a3a3c4602b150a05495e174747472788c0562a120a92bc8e8e6a8e930a9140913bd1180ac5424a525781c5d1c5c1d1e0291409c4c243605791d1d1c9d950224ef44602b150929495e474347472788c0562a125292bc4a6410578142,
  0x226a62ae206c11637a029138911095e57075757150717077529489bc89de68b0562a148a04e26126492bcae4ea28ee2b212713092bbcd160a45025126312bc0ec68eaee20f0168b05429140b12bcaeaea286ae0f1180ac5427130b02bc4e8686868f1180b4582b150578d51cd4d59644c5629137993bcd160a45024c52579451cd41c5c9d62a148a04e261605791d1d1d1da2c148a05095e5747514779636968a8cd4686f345829140931495e1707710738984a241405794504a24120578142,
  0x898ba98aa4a444d5e70ac4e24442579c58584de0ccc20ef0ba383a3838383c4c282c20ae24eae91409c4c25123905c15e9322883bc8ee282a20ec2ead232f170a04d8de2778b85228138984a24720ca0bc4e4e4ea2c282f170b05629140b02bc86868e8ed160ac54280af1293c54de47473505732768ac54291409c4c2e0af23a8b2928585e351527150760ac5228138984a24180579851dcc15cda50224ef03a450271309448e41705785c9c1c1ce26128905015e6105070738984a241405781c14a24120578142,
  0,
  0x1414343174948892bcf1509c48886af03a0b0b1b499841de69278a1bcae0eae0e0e0f12493c50de5761573768a85228128a82bc2e2e4a4b105781d8454dd25a22caf0ca4455de0768b05629138984a24f22106885e273525278a1bc6a6a0ef170b45429140b02bc4a4f143795c9d5da2c158a85015e75278a1bcaeae0aaed160a85228150579849e286f2ba18382839b83b454291409c4c25120c02bc2eaec20e0ed150a45024150578149d841ce26128905015e1707610738984a24140579841ca24120578142,
  0x9093c505e4363433788a04e244435791d1d1e5c9e286f32c8a4c4602a33077a230168b0494a0af23aba3aba3c0b4c0c4602d13577a230168b04e24a605791d5d5d1d1d5e02d160ac52281635791d1d1d24cc22ef02c89bc4602813077a230168b0494a0af139aa39aabc4602d160a85415e4343272775657950a44c664ef3458291409314d5e5757395188bbcaef266161795d5c1c164623012077a230168b052281389849520af2babb0abb45829140a1abc8e4ec60e71309448280af1a9ab0839c4c25120a02bc4e4810578142,
  0x12127890bc0e2612713092bbc820eb1421448284af23a38382a49c4c248ef30c46025125905415e4747471739393898491de6388c05225125905815e69655797b98b8094482652f3094c3de2e15294482c8ef238ab1a3949b851de27421c4c2512790c82e4af34b08b8294c44e261289054d5e3535214765370a3bc8e8438984a24f21905c95e07059717818158a84e261289058d5e353561470930883bcc28438984a24f21905c95e43392309abc8ec773011497a4c150871309a3bc4f1180a04a24b20b02bc4e4e4ec66ec71148a04c25120b02bc724811779841d84541ce4e2612357a0291409c4c24f605791cdc9d8c1d22713094482a0af1a9ab0839c4c25120a02bc4e6a10578142,
  0x90828283a44a24132579e41cd84824778141c5c4d06713094482a0af23a3838ba3b44e26128905415e69250a3bc0a8e0a0e8338984a24152578e5a22f2f0c9b0a248ef23a382a3a0ce26128905495e5757576327419c4c25120a92bcaeae2e0e820e91409c4c25120b1abc0a8eae0e2e4e91409c4c25120b02bcc2ae0a0e0a3212914092bbc0e91409c4c25124105cd5e172738984815e5707050738984a24140578141ca24120578142,
  0x2420a86924713778141e2301331449aa0af02839448240af2382a38198b44e26128905415e474775150547470970883bc2f11809c4c251279388641935791d1c9cd4145cd6230178b8562a138b82bc6a6a4e4e0a6ad160ac5425120b02bd024410779849e286f03a18a9b83b0562a138984a2417057a5c8c206f0282a1939b93c0562a138984a24170579d49c5c14e6230124778258220ef0498441de0738984a24f2710c82e6af238293b44a24130578d4d4e261205785c1ca24120578142,
  0x484551e024d20578550224af2382a04a244af03a04495e354748a04895e574758a04895e371715588abbc4eb1289108286af029ba4455de3797408a3bd1151a049a84af01ab8a9448841335795d1e0281225781c1ca2412357814142,
  0x2424a4a0f1110578152224af02ac4495e0768892bc0ad113579e4da28ef3bc495e174889abc0ee112578d4d5042,
  0,
  0]

theorem ok2_0 : span 19 table 2 tapes2 0 11 := by
  unfold span
  decide +kernel

theorem ok2_11 : span 19 table 2 tapes2 11 8 := by
  unfold span
  decide +kernel

theorem ok2 : valid 19 table 2 tapes2 := by
  intro b
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok2_0 (by omega)
  exact slice (b := b.val) ok2_11 (by omega)

def tapes3 : List ℕ := [
  0,
  0,
  0,
  0x113372208abca66a0a0e0ed158a84a241513791d4c15c25120982bc0e0e0ee2a60ac148a04a25020b02bc0ec2a22e4d151781d44141414141c162517105589448260af23b883ac4a241305791d1dc41562a128905015e6143710548a04a241405791dc220af02a382a84a2413057814842,
  0x8a9a94084462f29acbc44d5e13789b882662f4b9b940844a6f2b92051de034932889bc6271107781de2e1289408441613791d1cddd602b1247791c56022a6f23b04e2703114088c4af0391441de29238a0bc6e4210778141da45c258250221a3bc2ed1103781c54dd422c2f03c0582b1509c4ca6230944a041b057824ca28ef208294939448a41307781cd4dce5c2a1229a3bc0e0ea20ea111778a4a5e2e1207781dc2c1511c4e06230944a04420d92bce6e2131781c9d8228ef039a83b44e2623094482c0af3491450de4747075107689c4c46128905815e4173835093491de470751535088bbcc6e1105781d827031184a25022106095e05072890481de070360881bc82a20aa238988c25120b02bc8ec72f0158923bc8e4ef271143791d827031184a044625789d0c1ca04220982bc0a4110578842,
  0x82aba3b8ab82a4455de78b84e26127292bcf2f3118092bbc0e2e4a512092bbc0ec20e2b22122ef291409c4c28aef02b092290409c4c25124106495e15416105570548a04e26128905815e07076105570979790991598578b109e5e78bb9c8e12812995de4107570770b05228138994c25128106815e27798188c04826aef14849948440ef30a0ababab8484b04c248ef149a0505e0561304e261289409c4421106895e7181789c489de57475741813c5c27130a82bcaef22ef138913bcae82ae0ef161245027130b02bc1252128128904d1de570747471779096948a04c468ef03b09228138984a24820c20bc0e0e6110778151c1dc4152282409c4c25120b82bcae0e8eae0a9140988a2415057985051ce26121182bc4e4410578142,
  0x4d594c824ef38894426f1a9a899c4dc4133178d4248420ef1a838990840de5709576309b39b58a0895de0988b8562812893082e6af1a8183ac54291409c4ca6128906415e07310a0bc0e832ab01077825252525c2b12890511de49510a0bc6a4a7113578154291409c4c861289408320af1c91040de0921083bcb2826528103bc0e2e56f1169798d666e9e6e20a1251abbd67165021134bcca6242b050a451c84409448300af2cc884cb94b8522812810949de07037505388acbd0142920bc0eb150a45027132990c25128106c15e039371081bcca65161795c8826af309104d5e092209abc0ef26223101bc52424521101bc060e060711c899148446af2bb8849de575731b7289048a5e88a44c864ef3299441de350788c05c49128905815e53394111c8d5e2932093bc12d20e8128904c1de3b328c1bc47135781e4d44206f0bc4602a248a04e251705780d248420ef1c91050de39613898481de07036507054948a04a241447781c0c0d62a148a09027132184a241a0578a490286f21a18383c884b284a45025120a13bc8e0e2e0eb150a45027132188c25120d02bd2642143780c84206f139383a45027130909415e4343170738984a241405780c1ca24120578142,
  0xa09385cde51089bc8e06ae8301489b882862f2b9a9bb89a09640ef1a9a9aab83ab839a83c48e8eae4242157795d1da6dd42292f03a84525e79790988c42050168b0589de354788c05a2c148a04d65120c92bcaeae2eae72a2107795d5d846584ca50211a3bc0e0e0e0f12bababb4a8851de71812890491de576532883bc0e826a0f1180b4582a248a04e26128906c95e692289abc8ec6d3118092bbcaeaf1180b096250505791d1c541ca241247795c1d62a1411c4c2a0af3498845de4753220a1bc0ef302147781c5c1e230168b05228128906095e4765718b228b4bc4e851617982913592111de474343656569696568b0562a122aa3bc8e4a91141798e15a5a522813898511de0788c0a02d1409aca25024106895e57074707472748a04e26128905815e4343412738984a24140578c41ca24120578142,
  0x49d5cc44821378c454dc85c2b1371050c5e15353557353565510abbc6a5262141781cd416257751369711888e68ef0b8a944824aef2bbc9c094486f2b928a944824aef34acbcb85624b307791d5c0dd4254271309a3bcf158ac1429148209027123d12bce2aec2ae7253026b25108d85e577948083bc0e5262141781d041627157575757712209abc42a21477864a020ef23a0a082c4ae8eaea2425120923bcaef170b454470505795c1d1d5c1d1da2c158a450262605791d1d1e4488286f23a3a3a0b283b484a45027130a23bc8ec158a85228138988c24821502bc2a8ec28e863250127790c1d0c1c1c16257474727574148a04e26128905815e4341712738984a24140578c41ca24120578142,
  0,
  0x4dc8c242f238aa398bc5426e20a10bc0a8e868e8e8e0e0e8e0e2a0f1239490850de93152890491de474703152890491de7979690978a84d641407795d1d1d9594256271309abbcf158ac142914820902713091ecd5e03471747392981359288462ef23ab91041de074707150788151d051d1c5da4e5446d229abbca6a21477a0488286f23838a8ac48eaeae0a925120923bc625115779e2e160ac0c4a0af2383a3a3839094451de68b054291409c1815e572209abc8eae820eae8e2a4271147781e04642522813898515de68ac54291409c4e06128122815e35292931128815e35353557571505570768ac54291409c4ca61289088360af2383a38aa393a4502713094482c0af1a8a82939c4c25120a02bc4e68105784c2,
  0x4151d1e15a24d2477964dc286f284d64633579051c1d1d1d1d1d0d1d5c9022af2183c40e130206627130934bc52913892c8284ef0bc0b0da9b84a5e409c4a24b427791c1d5c1e55a4e2612477a231081405a2c13892e015e474747470b475111c995e613294089de47475751083bc8e0e0e27123a383a991050de13052890495de0779880abbc0e2e868f1180b4582a248a04e26128906cd5e7922883bc8ef2d2a127113bcae92711577a23016828484a0af23a3b4a8b4b45824b357795d5d62a1481c4c2a0af3ca8851de5779510a3bcaeae65107795d5c1e230168b052281289060d5e577575592558934925e274288bbcc1489ac908aef2b8c94049de356979b387682b49e5e39798841095de0985582891c88289058d5e0751808a0bc1302f30a91409c4c28aef03c46050168a04d651281208346af23abababa393a4502713094482c0af1a9aab939c4c25120a02bc4e4a10578142,
  0x49c88242f02a0450de25033718482642f018383a183a1aba8850de0921098bc8eae6511578254422af03c4aea210579956228ef31b0a44a044ef049ba448444ef02ab84c0a450262327781d227037190a24420b82bc060e0eae4410378248820ef04949408a40ef32d0a404e5e4811c85de39255812085de29257812880de579532940855e1707880c1c1c248420ef0491041de29220a1bc1290117784c94a045231780c2484206f0181c4c2f012778e4e52047235798d5d5d8c6c2d228125779a6230148a049641641795cca22af0383c4602f04094482c0af3494a408e486f09949408a46af309cb2bcc46029128a0bbc5247143795cca22af0383c4602b048a04c241705780c0c9c84206f0182ab9408a406f03ab9c08c406f2b9104d5e572209abd0244135795cca22af0381c4124210778d4d4d41c256220ef1babca90a85045120a1abc0e0e5281115780d62a148a04e27032984a24220d82bc2642135781c1c1c9d4222ef245027130941415e3535072738984a241405784c1ca24120578142,
  0x4851e222c6f0283c4458de03359448c4144179a5a6230124779e454a241247791c545c55849038984a241625781c14541455a2713094482a0af31839c848c8bbc4e2653094482caef238a82a3a3b4ac9bb090262347781c1d847130944a04e221088324af30b489c460251347791c54151d1c24a5a26125778a4d022af0ab08e261289409c4421106495e07570779070b389849e5e48a04e26123aabbc8eae0e2b1078b84e261505795c1c5d8e2301389abbc8eae8e2ae168245027130b02bc2e126528103bc6e1252127130944828aef2b838b94b4451de3709689c491de57570768b08e261289409c4421106895e1707050979792778994a241447781c1d5c54155c1de2d148a41027132984a24220d82bc8e0e0f1114778141d22813814482a0af038aa39c4c250305784c1ca24120578142,
  0x484551c0dc26e20990bc868eb24c11378145582703114482a4af10908455e054763795891c91de47058089abcc1389c0c44e21312bcae0a426528108c55e21288a3bc0aae2e5123914c1de0547838888abc2ac138188a24e21105c95e952132908855e0747074761388a3bcca681157855827138188a24e21106095e75370b8bc47135791d255ca247207781d1c4da222ef0ab04e062289388441725795c8e286f2b91c50de27688a3bc92d1107791d95a228ef0ab4441de0768b04e062289388441825795cca2aef0b8b8a8b82b458251221054d5e2b228b4bcd2d2f20ae458a84a241515791d1c1c1c5c1e055cde06027032188c2a2af0ac05e0d058a84e261289208340af0b91441de57238a0bc0aaef2120ac1289388288ef0b838b89bc81a84a25020a1abc2e2a2a2b1168ac560a138994c25121106c15e57250a1bc8e5241107798d1e1cc222af304e0623093884c4af1492a849a42af18819c0a241305784c1ca241205784c2,
  0x484dc8822af1282838ba04a25020a12bc0ef1105791c5c1585228128905095e0715050748a04a241425798d4224ef23abab8ac09e2e158a85415e27788a3bcae8e2a8f1070ac54291505785c54141d2281289050d5e3535170748a04a241435791c1c140d2281289050d5e051715074894484414357815042,
  0,
  0,
  0]

theorem ok3_0 : span 19 table 3 tapes3 0 7 := by
  unfold span
  decide +kernel

theorem ok3_7 : span 19 table 3 tapes3 7 5 := by
  unfold span
  decide +kernel

theorem ok3_12 : span 19 table 3 tapes3 12 7 := by
  unfold span
  decide +kernel

theorem ok3 : valid 19 table 3 tapes3 := by
  intro b
  by_cases h7 : b.val < 7
  · exact slice (b := b.val) ok3_0 (by omega)
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok3_7 (by omega)
  exact slice (b := b.val) ok3_12 (by omega)

def tapes4 : List ℕ := [
  0,
  0,
  0,
  0,
  0x14321281088c5e35270713389bcc24140579d48e26af3498841de057528134855e7505269088d5e69717090498de1719289048dde157549689c085de130778b85a2c1581c0a24d21106905e074357577111c8d5e4371278a1bc4aea6e5025108d45e434343054105881c1c8420ef0b838b90ac0a040ef0383b9b3c41de270580b0562a138984a25021106815e69696111885de1707070758a84a24140778ddc420ef13914415e3758083bc820eeae3117789c1622e258a84e261289408441a0579c6041c5c658585a271309449e4320b93bcead2c223121bc0ad2c223121bcd24614378848c286f41ac041de4107391587b0481de75688b1bc0b1078b85a2c138984a25021106d05e170775090738984a24520aa1bc86862e860e0b0268b0562a128905c15e69136111885de1705710758a84a241407785c1c1cdcde2a2f13a182c45c4b150984a25021106415e170761690738984a24320aa1bc2e0ec262b021103bc820ef2cf117789c1584b1509c4c251281088320af21b2838a839c4c25120a03bc8682426f151781582a238984a241605789c14a241205789494e26120578842,
  0x4149c9c1cc5e2e138985015e151503433721083bc529015178151d0c0c1c1621551071321083bca6ea4321103bc8e0a8e8e0a820b10aa8838990841de39072190881de1719794111480de29252190881de0921083bc0e0e0b128a883a1a98390c8440ef1b98841de05276108bbc86d24510579041621551071321083bcca264321103bc6e6210778151d1d1d0416247056969411148c5e170729389848668ef2998850de47510788c05e2e268b04e261805791d1ce4c620ef04a990c84486f04b0845de470529272190881de4707030588551d949422ef0990850de69696111c85de1747470921083bc0e0e07128839448240ef28a08a82a08e26128905415e470507389848460af108182984a24130578842,
  0x15337137812c8660af1a91440de9525098bc072a4a131781414540d252283409c4daa4ef09c4602b15092082c0af239a81819b90840de47470707073547880ce5c4286f2490840de752389abc6e42103791d1d0d1d1d1d1e203292163581408660ef3190c40de7534092bce2117794da54447217794d0422ef1290841de2721081bc0e0e0e0f1239aa8850de5321883bca643135784c8620ef34b4a8890462f349290c8440ef34a8850de432724081bc8e07123b2b1ac08640ef3290c41de471321883bc260e4321103bc8e8e8e5246143791d1e24713210a1bd26d2a223901bc8ea6d26222918bc8e0e42107791c1c1d1d0e20363218a1bcca48103791c254422ef23a39490c41de07070743891c1d95c4206f14839448248ef0392a389ac08642307781d1d1d1c0d62a148a09027130944864220d82bc86868e8e069140988a24150578949d1c14e26128905015e3103032738984a24140578142,
  0x40c844c4ca04f21909015e4926081bd2a47127780cc49426af0282c460244ef2c542713091d415e47214809bbc0e8e0aea5026901bc8e0e8e0e0e0e8f103a3ba91c4d5e39294111c8d5e53694111c8d5e47471779093812886606f23a3a3a3c40e0eea52702510bbcd20ac22810bbca6a6268223908cd5e693108bbc0e42125021123bc0e0e0e0f10383b090c4d5e93534110c8d5e53534110c8d5e37693111885de070321083bc420a4821101bc0e8e8f123a38292b0a49409e4321203bc8e0650147780dd42524a04f2190901de474747470747891c1c0de44ca04521198bc8e8ea20e5120923bd1180b4582b151302bc8e8e8e8e0650131791c1d1c1c1c0d1e203132810891de474753238a3bc8e8e8e828e8e06d158a85228138988c25121106c15e7521093bc0e8e0e8e91409c4c242505791c9d1d04e26128905015e3103512738984a24140578142,
  0x10551210307070547881bc0a624f26901bc6e2f2a4a103780c862151507070548081bc0e0ed2ea62a2481c0cc5e07070705881c1c1c1d4c8420ef3090c41de7127893bc12eaa238121bce27010579d49d844a20379044e2070707071921083bc724310778848620ef0490841de393808bbc0e0e0f103838383ba90841de6121883bc4a4310778248420ef1c9c0415e27310a1bc0a0b103838383ba90841de6521883bcd2ea4621121bc52ea4621121bd0a7010579c4a020af2082c486866e70117781d95949c1ce2612890501de21313898495de68b0562a141141815e07535108abc0eea70107794c86286f3090c41de093108bbcc243103782484206f0490c50de0505886484286f399c045de0709210a1bc0ed2a2115781c1dc484e2612077815a2b150a450271309448441a05790c1d0c1c9c1d228138984a241605781c9c1c14e26128905015e3103312738984a24140578142,
  0,
  0x24e4512178dd0c0d041cd48620ef3c9204c5e31175324081bc6263102828183818383ab83838aabc4060e0e0eca42107785c8620ef2bababab8aabc4060e0e0e3242107785c8620ef3c90c41de0921083bc0e0ef2b0115784e205058751893bc924821102bc6e621057894955d94a04f2190915de093809abc2e43107794ce026af3a98841de07155788141c1c1d948420ef3a90c41de57575757153588d4d45cc420af1a84ab8393bc5c25120a2bbcaed160ac5429021302bc0a0a4e4313578dcc420af3c90c4d5e712189abce243135795c1c1c54d62092109abcae126221101bcae0eae0e2a0a0ae2e70b6af14391cbcf170a3cd0882f2b9ab4562a148a04e261289408441b0578d4d4d4555d5d228138984a24160578d49c1454e26128905015e5321212738984a241405784c2,
  0x15923898bc624e424e6f02612c09e4d24309bc06620a4ad11277944e2612890c82a0af04c08494482472f204da4aef2b8c84c08594482472f445628136a2bbc0eae060e0eae82c2124aa291409c4c28c6f2bc0984b150a450271309449a41b41780c1c1c1c848420ef03ababababab89c406324310379e486206f0c9490c84406f3181bc90a40a04721202bc0e50157794ca02aef0981940844aef2bb0988a04aef3194055de0707881c1c1c1c0c8420ef03b4a404d5e534809abd269013578d55d5e2030707072121083bc0eaeaeaeaeaeaf12b9a83bcaba408e4330378d65dd4e26125778d6230168b0560a1605795d5d5d5c0ca02aef2bababababab9ac40642502112bbc0eae0eae0e0a86b1157796248227795d5d5cd5a2b150a45027138184a24220d82bc6a6a6aae4eeb1140903bc91409c4c25050578d49d5cd4e26128905015e3503212738984a24140578142,
  0x4140c948a206f1b819c4c25120a02bc06d2f0117780d949a24ef1282b0a44a24aef1282b2ab84a8ac5047031223bc26b150a45027131184a24d20d02bc06caf01357a1484206f3291c50de252789abccaca7021101bccaf013578d5ac902aef3c04d5e5924083bcf013578dc65444f215781e2030707075721883bcc25010779952022ef3094040de1934092bcf011778dde0206f1bbc040de07881c1c1c1d5c8620ef0394041de695809abc12b013578d4dc90206f1292040de03881c648a206f0383ab90c41de0728083bcca52902311abca6527022918bc0ef011778a48c26af328ca889e42af03c40e0e5252b023901bd0a124721101bcd20e52b02811cc0de076957492813c8642435798ca026af099404d5e532809abc2eae7022901bcc66b101a992040de7524081bca643135789d5ca048203789494a04f20778a48626af0b90c4d5e252189abca64f107784ca0206f1ac40eaef0117781c2414640e2e062f2f0bc44e2612891c82c0ef0490c40de070521881bc0e52ae12720a91409c4e06153778c484e26120778d562a148a410271309449e4220d82bc6a6a42e25120903bc0e0691409c0a24150578d49cc4d4e26128905015e3103132738984a24140578142,
  0x828182819c4a241305798544a241207799595a44e02f13690515de0307051505199551809c4c26aef20b418491409c4c25123906485e21172810c81de573521083bccacad3168b1657985e2713793c82a4ef03ca82c44a241357781c541da61d162caf405a04caf03c4455de13888abbcf170b45848238984a04f2190ad05e0507073121083bc0e2e5021903bcca70107785da5e5a04721779940c8e4224378e49422ef0a82c40a0e0eca42107789c5ca0432077815e48c22ef34b4045de19712810c90de9337883bc2aaf102839c914415e2121083bc062e5021903bc0aaeaeae2e2aaf1029b9c041de0717091988c04825e389848e6aef2bb2bc91c8c486f2b838ac4602f070b45827130c02bc0aae2e45105799424de50205789da022ef02ab83b89408640ef2b838aabc4820e0e0a4210778944ca04320778655d2045203785d5c0c8420ef0383abc4ca0f2b0128904c1de57150557481c4c25120a82bc0e2a0e7130940c15e2727310378b84e26140578142,
  0x1212527170503389bcc25120a90bc06c26210579c482242f2893c04585e0780883bc82c158288a2886f0b94458de0521133578ac4e06d31144a04220c92bc0a6a0a6aca47143781cd4d4d4d5954422af1ac40a4243105781c1ca020af328b9c086406f03b4b4045de652388bbcca2e7021918bc2e0607134b4b408c42ef028b83b8ac5425120a03bc0e2e0e0a724ac336113bc4e6eef1157a02f058a84e251281088320af0283b4914415e292309abccad2b022901bc0a0ecad02311abcd272d02311abc2e46135785d954422af03c40ed20e2e0f2f22713093cbcc2b1509c4c25123905cd5e35356922882bc6a0a6b1068b0562a128905c15e053521882bc2e4510578c41c4e2048231789de0262f048bac08a406f0b83b89c08646af1bbc041de0303881c1c24e04323179d5d4145c1c5e230138984a241635781c5c0d0486206f02bcb1455de3588b45a0b1509c4c25121106815e35656569790568b04c65120ab2bc6acaa210778140da2b038984a24160579c482242f038a9c0a24130578d4d4e261205784c2,
  0,
  0,
  0,
  0]

theorem ok4_0 : span 19 table 4 tapes4 0 8 := by
  unfold span
  decide +kernel

theorem ok4_8 : span 19 table 4 tapes4 8 4 := by
  unfold span
  decide +kernel

theorem ok4_12 : span 19 table 4 tapes4 12 7 := by
  unfold span
  decide +kernel

theorem ok4 : valid 19 table 4 tapes4 := by
  intro b
  by_cases h8 : b.val < 8
  · exact slice (b := b.val) ok4_0 (by omega)
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok4_8 (by omega)
  exact slice (b := b.val) ok4_12 (by omega)

def tapes5 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0x44cd4d49024ef1a9aacc3c565e0575471c4c264ef3c5c27130921415e279521093bc2a06267130913bc0eeac141121bc0a6e321449c4420b02bc2a4250127785d0ce5e5844621778dc1595e5a0903193109de432121083bc0e0a0e0b1309081c99b9409e432120abc2e520e0652262670311409e432131abc72c2117785de49020af0490841de0707070589841e4d844622779e595844624379948c286f14b9abb08c6463177824c622ef3cb2b088c486f03b2b088c40af3291850de2122082bc0e0b1309094bc899409e4321228bc52ca4252d0319389882af218498c50de09372917616138188a04f21909945e0543432122082bc860b13c92bcbcb0a384b84c64c2f01b8441de9748a04e26128910864184378e5e58446217789c8420ef1081c9899409e4321228bc0f0278b84e261505785d949020af32838b83b48483a450271309448641743798484286f039393a89082a45024e2f1282a04e2612893c8641707781c1484286f03b99bb8dc444ef3290c415e91073898490de88c05c4d1613052281389848d60af21a18b838a839c4c25120a21bc2e0e6e26c221113bc33025120921bc0e0690141781cc220ef02b85a2c248a04e263309448441b05785d84a24120778dd0424ef21a082a08e26128905415e15410305389448441405789c94e26120578842,
  0x5d48e286f21abc0858de57810b1bcf0581389882af1aa39b9aa3b48ab850244ef44602e158a848ec26f1ab48b839385a5e1770a44ce41435795c6c9c2d2f0ba04ce51327791cd51cd51d5c1c0cc6022eaf30ac542512710551de88c42050178b8562a133c89bc4a6310378d4d4d4d4d414a0286f0190841de0735350788d55cdd444220378d4d4d4d4a49486422077994c494c650219a3bc6a6a0e8311a89a49084d5e132109abc2642135794c8426af02b498888406f128190c84406f018181a0c46a4f26d2a223123bc8e2626432111abc26c6432111abc8e8e8ec2caa223101bc8e8f12394b8849de1963699738984a24144779e4160450217781d1d06230171245025120b82bc8e424242143791d4c248642231791d1c248420ef038383a0c48ed272e71051a88c0de4347095108bbc8e86860e0e0e0712183a3a3a0a45026228905415e430325254748a04e26121282bc2e868e82871180ac5424752178142,
  0x9a89a888e426f1a9aa39aa8c05a2c14094544de35573547353535576969796988c04e061427791e230168b052281389448e41a13795cd4d4d4d4d55c1c1cd4d41e257573535353557091709319408468ef039a83a0c4aeaeaeaeaeaeae520a6321103bc0612a2103795d0625743574757612189abc8e8e8e8e868f123b090c41de1927519738984a241447795c1c84c22aef44602c258984a0c0af23a3a990850de074751072890491de0751612890481de470765093898490de88c05a2c158a894282389848d60af23a3a3a3a1a3a1a1a1a3a381c40670135781cd4d41d22813898484a0af149c045de074307414148a04e26128905815e2525253180b45025142178142,
  0x898a8281a38aa990ac54291409c4c241705791cd4955d95ed88326f385164d2f3c5c248347795d058dc251209a3bc8e6aaeae4a4ee1589448288ef1a90a884d5e5795611728904a55e410748882bc4a811057815a2a141144a04220b9abc8ec158ac144a148a09027135906c4de1537230a3bc6a6a6a6ad263135781c1cd4d41e235692551120855e353535350921083bc0eead27024102bc6a0a8311a9493851de172109abc524213578a48426af1b9084d5e29693111890de29093190881de69394114080de1728081bc4aa2107781e235695108abcae06062652c22813c8642517791d4c84286f3290c4d5e47474747470588e5a4c446217791ce5c4c650247780c84a24124779a425e59ea1261a3bc06f170b45447020b02bca642143791d1d1e1484286f289394482486f23a3b29c90a850671307799424e2612437905a2c158a85228240988a04620d82bcc28e868e86ca62117790c1c1c1c140e243074307470548a04e26128905815e43034705470548a04e26128905815e4343312738984a24140578142,
  0,
  0x2420a6e866a0a0ef114979a50c6e23578c5228138984a24320b82bc0a42147791c0cc4a24124779a5e51de222ef3c5c248347791d0d5ce5e49c2d2f389292b45626b3094482c86f2184aca1b4bcac542512710551de470760ac560a250a4504813598483642f02a1a1a3a1a18490841de0747070715890c150d1d0d0c248420ef038383a38ac4868e8e8e8e124214379955ce046235795c24c642207791ca4c620ef2383c4868e8e8e8e8ea650135794ca026af23bac9bab40a04231578848422af0ac48e1242107781c8544a24124779e4dc85a586b12893111de6337082bcf170b05606228b02bc1242135781d5ce4c448205781dc48420af038b93939c4c25120a23bc0e76a1107789e28ef109c050de1909389848d5e295088abcd160ac5429148204e0512310ac15e610535273809abc6a4e7011778d4d4d41c1c56235073535611548a04e26128905815e35073515471548a04e26128905815e5327212738984a241405784c2,
  0x4c486242f1292a0989c4c25120a02bc8e8e8e860a42b120923bc8e828eaeb150a44e262309449c419057904d50d0d1d0d1d5cc426af23bc91851de3547890d1d0d0d95a40d0ce02d2f32a40c65024109415e4347571309319408468ef23a3a3a3c4868e8e8e8e8e8ecaf2902311abc8ef246147791d4d2026af44866a8e8e8ee243143791d5d1d5cd55e247712189abccaca0e0e7130934bd118091cd5de57575788c05a0a138909815e5757052157712813c8642447795d5d5d5c25222d2f1c4c248357795da58545a25120983bcaeaeea12713091abd1180b4582b15828520713091ac15e57573557570517319408468ef2b9a9a9aabababc46ae65012778d4d4854220ef245027130941415e35573535473548a04e26128905815e3535352180b45025141378142,
  0x10321090bc0a6a860aa29138984a241505791d0c950d044d228138984a241605791d1d0d0d1d0d1c5d4cc64f243791d0d0d1e243474343474347571361319409e686f23a19b94bc090406f23c486268e8eca96b01177994a56063279190d5e474719572810c80de03030303890d1d1d1d1c1c5ca043243791da52026af23babaac08c406f1492c40de47891d8d5ca043235798d8c5d95a522713094482a8ef5c91c415e5765498818c9e4241778dd94c64f207791cd6230178245025120b82bc0ab01637a1e206f108b9084d5e5723081bc064aae0a502790c8488ef02a9ab829409e432121abc0a4213578248426af049084d5e09755811890de033588e4c620af14b089ac09e4234778d4d55c94c4c64f2119abcae52e26327908d1de3535350521081bc4242103780e2359338093bc42e25120901bc066f131780d22813814482a0af1a819a9aa1a044c5e48a04e26128282bc626a626a6b1180ac5424751378142,
  0x121050328904815e1505471530944a041405790c4c84a042207795c5da62301239a3bc9722e130914bccad2f2aec32792c8e43547791c1c151d9424e261247784ce22c6f0abc5c2c2411c4c251281308441b4178151d1d0d0d1d1c245c4cde63281a1bcca2e26126f319408488ef21a38ac40a8e8e8e0ecad023102bc8e8e0a260642502790c8488ef048b829bcc6423077994dcde63207791c562053921882bc8e8e8e0a8eaeaeaeae2b134bcb4bca45027130a2bbc8eae8eaf1078b84e261505795d5c1c5c1c6464e26121778e2612891915de57230a1bcf24e0b1180944d5de071322082bc0eae0eea12713092bbd1180bc1a2d060a4502713091ac15e055717272707173798ca04240578a5a022ef2babab8383838ac412120e2ee1309448280ef2183828aa40e26128905415e170721288abbc0a2a91409c0a24150578d4d4e261205784c2,
  0,
  0,
  0,
  0,
  0]

theorem ok5_0 : span 19 table 5 tapes5 0 8 := by
  unfold span
  decide +kernel

theorem ok5_8 : span 19 table 5 tapes5 8 4 := by
  unfold span
  decide +kernel

theorem ok5_12 : span 19 table 5 tapes5 12 7 := by
  unfold span
  decide +kernel

theorem ok5 : valid 19 table 5 tapes5 := by
  intro b
  by_cases h8 : b.val < 8
  · exact slice (b := b.val) ok5_0 (by omega)
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok5_8 (by omega)
  exact slice (b := b.val) ok5_12 (by omega)

def tapes6 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0x50c9490286f3ab8849de37782c09a4b41578d4148626af1a9ab190c4d5e61075350a04da686f44602f158a8486c26f039a92c404d5e757809abc4ab0135795dd4c44d235789c8420ef0383839a83c40e4a4a107788544c44323579d5a5c44721778e44cc44323578250422ef02a19884a5e2812090de0707070707881ca49620ef3a94b888e486f3abab888e42ef0392899889e43335781dd5a4c44f2199abcead2e223921bc12a2107781c254420ef3a90c505e41881c949a20ef30b29888646af1283b09c0c44333578144cc443235781c4cc4432357814a424c44321183bc4a4a6221903bc0a4a6221903bc4a4a622191abc4a43141790620721032710881de65220a1bc12d2d2703110cc1de61133110c81de0713633110c8466af34b4a0888486f03b4a0888486f02b4929888a43305798488286f0190c505e4188c4c4282f0990850de15218b2bc07022810bbc0ed2e22390bbc1226c26221908d0de65654111085de0721083bc0e0e0eca431417906221580a0bc8686cae2117794d4d44452177995950444217790c1c1c1c1d06243432727510938984a241407790d0d0da48e20ef21909c0505e4380ac54491409c4c4612890e815e61228a1bc0e8606065120921bc0e86c248107781c1d0d0562a148a09027131184a24320d82bc860e4a86820e8291409c4c46128905c15e2725272588c0562a142178142,
  0x2f24513178948a26af2ba3849de4947093bd10681349682af01a39a9ba1a1a1c4602b1347780e555c142edd62a12797a2301509bcd0a0ef2c542713093496c4af0b819ba409c40ef0182a4041de650579311409a606f149c9888842ef0390841de39074809cbcd74aaa52930bc4a0ab0369ac8842503781c0c1c1e20707054913281148462af028a9c0c4406f3082988a0406f3098845de65254111491de0707070707880d4420ef23a38290818a9409e4321203bc06ca5023921bc8e8e1282107791d1d1d1e27351083bc424e10778140c4e14a04f2190901de7953213818884606f34bca088a486f29b49888842ef34b4a088a486f02b29888440ef0184a8840de7951081bc83129a8841de4769228a3bc8e0ea66222121bc06521226502790c8480ef23a3a3a3b0910505e47891d1de484e050217791c4c84286f238490841de0707070743891d0ce48a28ef3c90b08a042ef2981988a048ef23a18383838381c48e868e8e868e86060e060e8712181a381b091451de07434703414168b0562a148a04e262309448360af23819881a18383a1a3a0ac54291409c4c251221088340af218393a1b2a8450de68b05228124290bc4e42121782,
  0x4dcdcc44521378d4d4551c554c1455a2c124778240dd5d5e2d1409850d5e68b0562a1389849a4b825781c541c55d520206f038390ba829889a42335781cc41c16207070707070765613111485de0707070707881c1c1c1c1c1d1d1c9cc420ef2382a3c40e0e0e0e0e0e4a62107782424c442235795ce020af0b94040de4105881c1c1c1c1c1d1d1d1d1d1d062474779036114085de4753210a1bca6266221121bc0e0e0e0e0e0b123a1a19ba99c0c440ef2982988a040ef2998841de434347434105890c0d1d0c0d0d1c151d0d0da2c158a45027131184a24320d82bc0e86868e86a662143781c0c0c1c0c162434307070315470507430568b056291409c4c461289148360af0198819aa19893b85228138984a24170578142,
  0,
  0x8990c485e074305574335054978a4490de6503655178b45226144379a2c158a84e2612692e0d5e05050305030707052157581888e662f03838a89c4820e0e0e060e0e0e2ef2622390bbc0e0e0f1038281838183abababab8aabc40a064210379955ce045235785cc420af3290840de192288bbc62143794cc420ef0b849888440ef1b98841de1731083bc2a6ee21477a203070707070757575757573588155da49da050217795d5cc44720579248426af2bb29888446af038383838a9ac40a6a6aae62105795c14c450207794cc426af1a9a839a9aabc4ae0a6a4e7013578d5a4e020ef1a9a839a8a9ac40a6a6a0e6a2e6213578d4d55cd4d4562353507353535571505353568b056291409c4c461289148360af039a81a98a9093b85228138984a241705784c2,
  0x2424e6225902bc0eae0682624a8606e6b150a45028aef34582b148a0490c42f20a08183b290b092b0c40e06823909495e2951081bc0af29022918bca60a4721118bc4a0af26228120cc5e31071789041c1c0c1de4c4286f309c045de7965239088c5e69294811495de17228abbc260f10383818383abababababab89a40455e880c1c1c1c1cd48420ef34bc9c08842ef049084c5e0531081bcf20ab031101bcd2a21437a152022af44060e0e0e0e1242107795d5d5d5d5d5e257576379173818888686f2bbcb2988a04aef2b8984ab849409e4321203bcaeaeaeaeaf12babab98841de2521217117681409e432128bbca60a6228103bcaeaeaeaeaeaeaf12bab83ab84a4041de575757510521481888664ef2bababc4ae0e0e0e0e122e7031113bcaeaeaee6067031113bcae2b103838183a482b4988a045357795d5d5d5c0d249626af03c4aeaeae6aaeb1509c4c24550579d48a206f18abac12045313782,
  0x143277811c815e25252208bbc4a4af248131789565c2712057a230178ac5424f621781c0d5d654de0622698abc82c25110378950595440d4522813898509de4158a45027131184a24d20c82bc0e0e0e060e0eae7021901bcca9011778c45d94c44f207784d94c44f20778940c4d44502798abc0f101b192c41de0365657811c8d5e17253113c90de65533810c80de6558098bc6212c26227903bc2eca6227921bc6e92a22790abcd3101037a2030707070761612810881de07573810c80de3703281088c5e0303030389048486206f038383838b9408440ef32b4a408846af29ab9c086462f3c91440de572209abcaeaeb022901bc42621417a2416327083bc2ecaae6227910c15e6905055721881c0a04321298bc0ed2ae0a502790c8480ef03b4ab849409e432121abc0e12502111abc12ae6227903bc0eea7021901bc2eae7021901bc064310378d62413535572289abc2e4a622791abc0e52ae12502790c8486af1a9abab09889e40ef1a9a83c4d2caf2ae0a7028120864250378d52d2c242ce22f2f0cbc5c2512410555de29298749416d770a0bd16f1709449041557781c5e08f170a2ca24164778d4d4d55c8e20ef1ab4abaca4c05027130a03bc6a6b1158ac1228138988c24f21906c15e07033509510383708abbcae2ef1709449e4820b21bc6a6a6e4810778d41d46c6022aef34aca4b8560a13898541de0358a852290409c4c4612893c8360af24a084d5e6135489048d5e0561409448d5e6938081bc0e6a0eeae21357a231081405e2e158a8604de3535353588c0562a141378d4d5e047213782,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok6_0 : span 19 table 6 tapes6 0 10 := by
  unfold span
  decide +kernel

theorem ok6_10 : span 19 table 6 tapes6 10 9 := by
  unfold span
  decide +kernel

theorem ok6 : valid 19 table 6 tapes6 := by
  intro b
  by_cases h10 : b.val < 10
  · exact slice (b := b.val) ok6_0 (by omega)
  exact slice (b := b.val) ok6_10 (by omega)

def tapes7 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x26a4515379948a2a6f3aa8849de0751090bd10681309482af2ba3c4d5e412609bbc824411578149e26ef2191854de37410507588b2bcd31180a3d0286af02b18bac458de88c050664ef44602b1509c4c24622402bcae90135781c5d2026af348b9bc09205033578d4dc0c4e02512099abc0e6a6a4ac21517906230168b052290409c4c25120d89bc0e6a0a26502110abcae1242823813cd0de21253813c90de052561372813c864243578d5e4e04f243782594a595045023109015e79793813c90de31053813c90de354188dce020ef038290ab9c09e443177814840c54a04f219090d5e03692811890de057169152813c864243579a5a5044420778259504442077985a5044420579a48820ef03a0c4427010778849c20ef12929c09e42ef3490b08a042ef0290849b9409e432121abcd2d2622190bbc0e4a424a4a82281108480af03838383c4427010778849c26af1092b4a49409e4321203bc42ea0e42502790c8486af34b498886486f01bab09b9409e432121abcd2c26221921bc426ad206502790c8480ef34b4b4a088a44305798c94c44324379848826af20c406d0141790de494e04f21779a5a50444243790da5a4c443217781c1c1c1c1d06225480a0bc42d2d25027120c1de651761076114088424277825850444243794c0d4c4d04502210909de377961132813c8642443790d940c8415045022109015e434303692812081de438884e0282f21b99b9c09e42ef34b0a0888486f21b2b4b2a890444327781c1c1c1c1d0e2414303513813c85de69410a1bc86a6d2622190bbc860e0e0e0e83102a0841de0743655181140895e0707414188c05a2c148a04a241821789c1c9c9c95cd4da281331a1bcd160a45024f52178142,
  0x2066e6222109bc0e8e2a8e2aa60aea713092bbc0a6a0a0a91409c4c28aef34582b1509c4c24c25412bc2a2a062aae0e0e8e0a6a0e0b10a8a838383839398845de75210abbc4e62147789cc428ef0282c4ae0e0e0e0e0e8e8e12426222103bc8e8e8f10383838383838383bcb89c0a040af038382c4ae0e0e0e0e0e8e8e8e8e8e0b12bababa3a1ab838383838382c48e8e866e0a702810bbc0a265021123bc2642143780c1c0c0c0c1625747434743570303070307438904541d1c1c1c1c0c0c1c141624747073103434705474760ac54291409c4c4612210a815e430715051543592907689c4c26aef348b92a882b4522813898555de68b0562a138984984a83578842,
  0,
  0x2064212178155c1c54155d0415d58271309abbccae2f170923bcf170b454291409188900af02828382a38383ab8a83838ac40a0a0e0e0e0ea67011779d48428ef239c82b409e46af218ac48e0e0e0e0e0eaeae8eae8eaf102838383838383838383a38ac40a0e0e0e0e0eaeae8eaeae6b1029aa3a39a9a9a839a839a8ac40aae6a2e0a6228102bc06a65021123bc0a4213578d41cd4d41cd6235072771381108d5e35350757811758984a24144778d41d6228ef239a9ab4582b150a452081381448842b05781414d41cd4d4d41cd4d4d4562350735350335035778a8491de157169409b48c5e3568ac54291409c4e06128112815e350747155315497541609c4c268ef24a492ba82b0522813898551de68b0562a138984984a825784c2,
  0x286269022101bc0e4a46117781d5c1594e2612477924c41546230158985095e58a84e261261298d5e074747570763512890491de074125415788c05a2c148a4102713094483642f2083838383a3a3b290851de47474347891c1c1c1c1c1d1d5d1d5d1d4da026af448e8e8e8e0a42a606502790c84886f23a3898194084462f239491051de4747891c1c1c1c1c1d1d5d1d5d5d5e2473547474747355735573557895d5cd495c52044235781484a042231795cd4dc5dc414a04f2190901de35355735891cd4d51c245d2044207791cd55cd4d4d4d62573535070757355735353515881cd51d5cd4d51cd6230168b0522812890604de4757353549508a3bcd160a45024f513780d5d6045213782,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok7_0 : span 19 table 7 tapes7 0 11 := by
  unfold span
  decide +kernel

theorem ok7_11 : span 19 table 7 tapes7 11 8 := by
  unfold span
  decide +kernel

theorem ok7 : valid 19 table 7 tapes7 := by
  intro b
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok7_0 (by omega)
  exact slice (b := b.val) ok7_11 (by omega)

def tapes8 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x899a9a8a9298c415e351517688a0bce168a0cc9de68b0562a122282bc6a0e6b22c76ee11697a050224af10bc4e26c229054d5e1931289048d5e57588b4bcd22ed26e0e2e06f068ac54291409c4c300ef3c5c2d1511c08ac0af0a9a9a9a9a9a9a9a839a9a82c46a6a6a6a6a6ae24f13578d5c55ce04f2057815a4a04420578d5062350735353535073509213110c8d5e35074188d4d4d4d4d4d4d4d49cc420ef1a9a82c42a860e6e70107790c1d9584c443235790d0d0d0c162156937695113c8a62af03838383838383838382c42643143781d844cc44320779a41c0c84e2612890510de4b614311089de59659189e5e57539b25894bcb2e368b055e41527795de494ce61265785c255c1c241da2d058a8522813898609de0778b85a2a23813c82e0af0383b0b498886486f03a88394482486f0481bc5c246af34582b150a08a0c0af21a18383838c90440de0768b05629140988a2e0af139383a18293a1b4562a148a04e26170578842,
  0,
  0x9083a182a3b9b9bc5c248ef34582b150911415e07075703312890491de190978a8495de575778a8495de78b8582b031115815e050707070707070747070707881c1c1c1c1c1d5d0d1d5d0c56247070707070707070707470788150d0d0d0d0c1d0d1d0d0c562053527273810c90de2738083bc6a6a0e6a6a6a6a6b102839a93989c08448ef1a83839a9a9a839ac4ae43135781cd5a42485a55cc5e2e1289388c41635795d5cdc1cdc1d5c1c5d82b150a45027130b83bcf170b0560622893dc15e35350735650907570378b84a24620aa1bc32e2f170921bc6ad160ac5429028109c15e3535153535091778a8491de0568b054291409c0a2e0af1aa39a9a9a9a8ab0562a148a04e261705784c2,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok8_0 : span 19 table 8 tapes8 0 19 := by
  unfold span
  decide +kernel

theorem ok8 : valid 19 table 8 tapes8 := by
  intro b
  exact slice (b := b.val) ok8_0 (by omega)

theorem cover : covered 19 table := by
  intro a ha
  change a < 9 at ha
  interval_cases a
  · exact ⟨tapes0,ok0⟩
  · exact ⟨tapes1,ok1⟩
  · exact ⟨tapes2,ok2⟩
  · exact ⟨tapes3,ok3⟩
  · exact ⟨tapes4,ok4⟩
  · exact ⟨tapes5,ok5⟩
  · exact ⟨tapes6,ok6⟩
  · exact ⟨tapes7,ok7⟩
  · exact ⟨tapes8,ok8⟩

end
end N19

namespace N21
def table : ℕ := 0x29400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200000000000027300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a440000000000000000000000000009c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000027100000000000025200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c0000000000000000000000000000000000000000000000000000000009c0000000000000000000000000000944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028e00000000000000000000000000000000000000000000000000000000000000000000000026f00000000000000000000000000000000000000000025000000000000023100000000000000000000000000000000000000000000000000000000000000000a340000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b800000000000000000000000000000000000000000000000000000000093c0000000000000000000000000008c0000028c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d00000000000000000000000000000000000000000000000000000000000000000a2c000024e00000000000000000000000000000000000000000022f000000000000210000000000000000000000000000000000000000000000000009b0000000000000000000000000000000000028a000000000000000000000000000000000000000000000000009340000000000000000000000000000000000000000000000000000000008b8000000000000000000026b0028983c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c000000000000000000000000000288000000000000000000009a8000000000000000000022d00000000000000000000000000000000000000000020e0000000000001ef00000a1c00000000000000000000000000092c0000000000000000000269000000000000000000000000000000000000000000286000000000000000000008b00000000000000000000000000000000000000000000000000000a1668834000024a000000000000000000007b80000000000000000000000000000000000284000000000000000000000000000000000000000099e2b00000a0c000000000000000000000000000924000028200000000000000000000a04000020c0000000000000000000099800000000000000000001ed0000000000001ce000000000000000000008a800002480000000000002650000000000000000000000000000000000000000000000000000000000000026482c00000000000000000000000000091c0000000000000000098e29000007b0000000000000000000000000262734000000000000000000026100000000000024600000000000000000000000000020a000000000000000000008a000000000000000000000000000091400000000000000000001eb0000000000000000000000000000000000000000911cc000000000089dad0000082400000000000000000000000000090c0000000000000000000000000000000000242000000000000000906267a800000000000000000000000000000000002080000000000000000000072c0000000000000000000225000006b000000000000000000000000000000000000000000000000001e90022481c00000000000000000000000000000000000000000000000002230000000000001ca0000000000000000000088800002060000000000885ab000007a0000018c0000000000000000000000000000000000000000000000000081400000000000000000000000000072400000000000000000001e7000000000000204000000000000000000006a800000000000000000000000020362c00000000000000000000000000079800809c80000000000000000000080400000000000000000000000000000000000000000000000795a90000000000000000000000000000000000071c000018a00000000000016b0000079000000000000000000000000000000000000000000000000001e3000006a000001c60000000000000000000078800000000000000000001e1000006240000000000000000000000001c55a800000000000000000001a70000000000000000000000000000000000000000001c4000000000000000000000000000188000000000000000001c3698000000000000000000016900000000007094a0000000000000000000070400000000000000000001a50000061c0000000000000000000000000000000000000000000000000000001a45a000000000000000000000000000052400001860000000000001a30000000000000000000000000000000000068800000000000000000685670000061400000000000000000000000000000000001480000000000001290000000000001840000000000000000000059800000000000000000000000000060c00000000000000000000000000051c0000182000000000000165001814a00000000000000000000000000000000000000000000000000000000005900000146000000000000000000000000000000000000000058d270000000000001080000000000000000016251400000000000000000001610000000000000000000000000000000000049800001440000000000000000000041c00000000000000000000000000050c00000000000000000001250000000000001420000000000000000000050400001060000000000000e70000049000000000000000000000000000000000000000000000000001230000041400000000000000000000000012239800000000000000000001210000000000001040000000000000000000000000000000000000000000e50000040c00000c60000000000000000000000000001020000000000000000010139000000000000000000000000000031400000000000000000000e30000000000000000000000000000000000038800000c40000000000384a50000000000000000000000000000000000030c00000000000000000000000000029000000c20000000000000000000030400000000000000000000a30000000000000840000000000000000000028800000000000000000000a10000020c0000000000000000000000000000000000082000000000000063000002040000000000000000000000000001880000000000000000000061000000000000042000000000000000000001040000000000000000000021000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
section

theorem grid : gridOK 21 := by
  unfold gridOK
  decide +kernel

theorem checked : tableOK 21 table := by
  unfold tableOK includes
  decide +kernel

def tapes0 : List ℕ := [
  0,
  0x10515151515151515050515150505053105615107156107070707071531184,
  0x82a04485e,
  0x83988495e070750904815e60988885e,
  0x41d0424af03a383b04a641305785416028229905085e,
  0x1172771170739984a64620a92bc2a0aa229904c85e,
  0x4541c8620af0a8b93c455e05155724082bc6e49105789c9220af03920415e4723882bc0a0a0a0e4310578162,
  0x11737271707719159883bc0ed349a04e661299208304af03b88495e150515057134ce66129905885e,
  0x4545614c820ef4484d5e572788abc8e4e1157854541e2426af0bc08495e05054723082bc0a0e441057814162,
  0x454545424ca20ef039b9bcc90a522121abc2e4e11578541c9822af14cb8a94948a2432121bbc0e4ee6a4429488482af028b920415e054723082bc0e45105781414162,
  0,
  0x4141c8620af03910415e5722882bc2e4610578dc8e20af03920415e05079395878329144864246578c5cd488529109055e172608abc6e47105781c9c22af23914415e0722082bc0e4310578162,
  0x4149c8620af0b910415e5722882bc8e4610578dc8e20af029b924415e1789092bc2a6e47105795c9c22af23914415e0722082bc6e4310578162,
  0x4dc9220af1283838b8b8b8cacc45de7149a04e6612992082e6af23918415e253722882bc0b3390bc9a6c159a85c85e,
  0x8a8a8aab914415e053723882bc8e4810578dc9220af13924415e4724082bc0e471057814141414162,
  0x4145c8620af0b910415e051723082bc8e4710578654622ef120415e5724882bc0eca12a410779cd485225909055e095188bbc4c115791c8e20af03ac850de430722082bc8e4310578162,
  0x82a990c415e054722882bc4a4a2e8213578dc9220af12cba0c45de2608abc6e471057894941494162,
  0x22e481057894941c9c22af0b914415e4722882bc2e4410578945ca622af44e02d360acd4293409ca485e,
  0x4d494949494945416672169b0566a149a06085e,
  0x494d51e0420af03b08495e15151591092bc4a6a2a2a2a0ec2135785494944,
  0]

theorem ok0_0 : span 21 table 0 tapes0 0 21 := by
  unfold span
  decide +kernel

theorem ok0 : valid 21 table 0 tapes0 := by
  intro b
  exact slice (b := b.val) ok0_0 (by omega)

def tapes1 : List ℕ := [
  0,
  0x2628e82131794dc420af02a9bc840de5389081bc8e7211578141414141414140c944,
  0x829893a0c4c5e2525534909abca732105789494949494941414942,
  0x1034121094885e,
  0x20e25105791cd4c851235790494863213889085e,
  0x41d1d8c642911192bc0a8e441257814883214889085e,
  0x41564a424ef194455e05054722892bcae1242107781c8426ef399bc88d06329115495e592688bbce2105791c8a24af23a08415e4731082bc0a1245107795e044d23578141414142,
  0x16171270763190c45a2311292bc0a0b224c11778248420ef038383c88d0522310d495e0505230c8622d11889885e,
  0x414155d5e44b2205791c8e24af2391c495e07574112c8d5e0932893bca210579d488286f208415e0721082bc52461077824260655e4a426467231148a04421393bc1243107781d841c5c1d841dc686411c8c4522892c8642a35781414141414142,
  0x20aa64c14178151c9024af23920495e65810a3bca68e6829120c95e175341148815e1731082bc32f25226920bcead2125224108d1de530751a10a44243578141414141414142,
  0,
  0x4550c9822af13920495e5724092bcae48125795c9024af1283920495e736929134855e49813410c81de070351a10a4424357ad4a42f2f3c9b88e48ef4aa4948844aef1b93a8d08522121abc0aae4812578141414142,
  0x45c8e20af4093451de61082bcca481477a54962aef4c94440af2b91c495e5723892bc4a0e47125795c8e24af2b91c495e5791082bc0aae4712578141414142,
  0x14b7b518b49e5e0909428c44664ef428b455de0707231146223405781d1d1c1cdd5c643118090462262578d4941c8c24af1a9a9a82b48982f170b45629130964c5e,
  0x20a0a0a0a7292107788a24af1b914495e2722883bcf2105795c8a24af2ba48415e3739082bc0e521057814141414142,
  0x24e4410578dc8824af1293910495e351722092bcae44125795c8824af2b910495e472709abcae7210578d4141414142,
  0x9aa3bc49640af12abb88415e35355721892bc0e4312578d4d55ca4cc28ef038bcc9e2b221a02bcae165012978cc28ef2bcc9e24434178d4d4d4d4d42,
  0x55cdd5cdc8a311288d0d5e171519088895e1741082bc6a6a0e4212578d41c8424af03908495e3561140602f170b05026128928c5e,
  0xab9c44d5e053535353535350541410c05e2e158a44c251208e8c5e,
  0x113250779082bc0ac2113785dc4226f0bc0844de1591089bc264aea621157905a4226f20ac844de4199082bc2a6211578d4c44,
  0]

theorem ok1_0 : span 21 table 1 tapes1 0 21 := by
  unfold span
  decide +kernel

theorem ok1 : valid 21 table 1 tapes1 := by
  intro b
  exact slice (b := b.val) ok1_0 (by omega)

def tapes2 : List ℕ := [
  0,
  0,
  0x98a9a044c5e3560882bc8f011057855050d450d2684409ccc2a62f3883a983cce431380a20bca20ea20aa2a73390bcdc2d360b02bca20a2a0a2a0ad360acd429340b02bc6a0a2f133810bbc0a2b3391b856684af0b838b83a4d027330a02bc0f0360912bca313105795c14e6612057814840c842,
  0x14713081bce624131791c5415823310981bc06624e4610578140d025322104663111886085e,
  0x9a9444c5e155129904815e1557272990c8260af2b8ab1984415e056094c8641405795d945c14e66129905095e0579617890c98de1537308abbd2a6110578160264299448641605795d0d44155d0dce4e26282f02cce431380bcdc25321906415e055743736980893bc0ae139984a64620b12bc0aa20ae6d301127781542733094c8c41625794415cdce0224ef029ccc25323105495e7349308a1bc4e5321904c15e5765710739984a641425795c549d825320982bce60e5320902bc0a4110578142,
  0x4149d4cda48205785415c49ce66129905015e510571471739984a64420a82bc724c10778264228ef3082b882c8506733094c82c4af3498c415e9325883bd22125320903bca20ee20f2180a0ce66129905c95e0707415147711749a0d02733094c82e4af21b2c8441de5147150560a0ce66129905895e47075107710541a04e66129905895e6960883bc2e0ee20e8339984a641525781d449c5c9e42733094c82a0af23a882b882a0ce66129905495e712739984815e5147710739984a6414057814142,
  0x20aa20ee72ae1127785ce6612991482a0af2889b8b9b8449de1739984a64520a82bc8ec6c6e22e8139984a641505781c2414660253209a3bc0e0e06ae0701147785e028439984a65121906095e0747171707076163220abbc0f2170acd4293409ccc661925791d0d5d0d5c1dcdc5a626832417906672179b84e661299148320af2ba383a383a3acd4293409ccc2c4af23a3a3a38183acd4293409ccc2c4af23a38ba3b9a3b1acd42733094c8a41705791d1d1dc49e02934094c82a0af029494c8248ef038381c99c051de4707421ccc2532890c82e4af23a893b083a04e66129905415e374773470739984a64520a82bc4a6410578142,
  0x2ae46105785504541c54660224ef38a4d02733094c8c41705795d5d5d5c5504544e672169b05268139986015e47475127714907199149a04e6614577a672189c04a64c625791d1d5d1e4426442526813998515de99c86270126292bcae0eae0ea20e2ef2f212131381b4d6680ef38cce4293409ccc25323106505e735757475739833390c85de474343474343476388e4ca2a2f2198a1828b838cc2a4d027330a2bbd3390c4e028126312bc2e5247107785cc544245da46615a6c149a04e6616477816672189c049841625791d1c5d1e672189c05095e2707512749a04e661405791d1c849a20ef3493441de9109918549a04e6614577a672189c0498a4af23a3a8a3c8b1c4d46486f4ce431380931495e1707730739984a64140579c414a64120578142,
  0x10323882bcf293214212bbc4b105795d5c9c9c1c1e672159a852681605791c9c1c1dc5c5a6c149a04a641605785d5d5d1d950622ef2ba3a3a3b0a0c41de47070771895c1d1c1c1dc41dc58e672160a4d02733094c83282f2ba1aba18383ab83b8c884cbb4b4d829340a2bbce33390bcdc293409ccc25323906c15e2923893bc8686860e0eae0ee72e327330923bcc73390b4d8293409ccc25323906c15e470707470717077191853998491de6359a852683409ccc25323906815e474707071707734991709cc81de0759a85268139984a64720c82bc8e0e822e4e860ec149a04e66129905c15e577969910939984a641447791d5c1dc41c141642a1207791c1d2685409ccc2532891c8641a0579c49dcc1ce66129905015e1707730739984a64140579c504a64120578142,
  0x4545cd50820ef24aba48a9409e4522213bd2b16931637902672377a02d334931015e0747373707476107714919494969b0566a1463789da6c159a85268139984a64820da0bc4e8e0e8ec20eb350a4d027330b02bcca44107791d1ca50620ef03838bba8cb9848292acd4293409ccc2cc2f34d82b350a4d027328412bc0e0ea22e0e0ee21293226517978665e270178a84e6ac6f34d82b350a4d025328412bc4e2f2645107790c1c1c1d0dc41dc5c6270179b8566a149a04e66129907015e4343474361076107710919091969b0566a1427798da6c159a85268139984a64820d82bc8e8e0e8e0ee60ee70a130b0a93409ccc288ef03acd429341a04e661299208340af23a3a3a383a3c884bac0ac84acd4293409ccc2cc2f34d82b350a4d0250725781d1d451c1c5edd66326f49acbc5427332779a6c159a85268128392bc8f0a63107791d1c5c1dd5a42564252685409ccc2a4ef34d82b350a4d025072579cc9dcc1ce66129905015e7307730739984a64140579c504a64120578142,
  0,
  0x82839ba10425e196191095769b0566a149a0589de19254989bbc52c138190c95e634999c9c41405781d249e20ef31b1b1b1b4d82b350a4d02c82f039393938393b4d82b350a4d02c0af1c91041de6938883bc2e8310778a5062aef038c848c819ccc25320a13bc0e0e0e2f63428810979a66b26979942d822c6f048284b8d2685409ccc2c4ef03b4d82b350a4d068139984a65020e1abcc6c62e2e5283107785c1c1d8c5de6e169b0566a149a04e661a41789cd5a60ce04624778d4e4ce22ef1493445de1735273589c05e6e169b0566a149a06815e3922083bc524c117789c9c1c5da6c159a852681605781c0c1e0488206f0ca0c55de0923081bc724710379649e22ef4091c4d5e832389abc2e47135795c1c1e2178122083bc2e0e0e0e2e0e6e0ed360acd4293409ccc25320d02bc2e4e2e4e0e0e0ed360acd429340985c15e07b12139984925e1909917909519ccc253221058d5e070707619119399c095de09308abbc0e9342a04e661299448641905785c9c1c1ce66129905015e1707630739984a641405798c1ca64120579042,
  0x8293a39989e40af23a383a384ac9c8ca4d027330a23bd3390b4d824b505791c9c1d5c1d8da6c149a04a641605785c1c1d1c1ca020ef23a3a3aba3a383abb0c48e8e8e8e2ecad32b2a93409ccc288ef0bcce42d36094c9641741791d1d1ce49622ef238b82a89ca8a4d027330a23bd3390bcdc2d36092dc15e3507074735356323883bc6a6a6a6a6a6a6b12c93c45de592788bbca647135795d5d5c1d5d5c5c1cdd8e672169b0566a149a0d02733094c83a0af2babc29184d5e57575707570707197990b8481de99c85a6c159a852681399849760af0393a3abbcbc84a4acd429340a2bbc0f3390b4d824b20b02bc8e8e124413578248826af2383a383b0b4b4abccd4271307781e672169b05268139984a64b20d82bc2e4e6e0e733094c8280af1b9ab1839ccc25320a02bc4e4910578142,
  0x4141c5ca641227791cca50205791d1d1c5d8c65245d2465a6c149a04e6616277a672189c0498a0af23a3a38ba0a4cacac8a4d027330a23bd3390c4e027326302bc8e8e8eaf03032b2a93409ccc288ef4ce4313809314d5e05076969611791690990b4ce6612994482eaef0a838a8ba3b29c051de6159a4d0a8139984a65121906895e4707797979796119058199c86270139984a641857795c1c5d051ce4e028ef0bacd2685409ccc2532890c8344af3c91c41de174717058117959149a04e6614477a672189c05264c63579e490262f1c93055de3923881bcae0aa20ac62ecb0ad360a4d027330b2bbd3390c4e02532631abcaeaeaeaf3390c4e0286af038a8393a4d027330a02bc8e8ec24c157784c9a22ef40c08cc2a4d027330a23bd3390c4e024c53579049c141ce66129905015e3715630739984a641405798c54a64120578142,
  0x82bc8484a14a64133578c820af03898ba3a3939ccc2532890c82c4af23abababa3abc4e02b350a4d02c0af048cc1c4ca641357781c1c5d1c64e028ef03a10e66129944864172579e55da4160e42f33894c82aaef03ab8ba3b29c051de17421ccc2532890c82e4af3cbcca89acd425320a2bbc8eae6e8e7270147785d08733094ca24320b92bcae8e8eae0eaeb350a4d027330b1abcaeaeaeae060eb350a4d027330b1abcaeaeaeaeae0e82b350a4d02733094dcd5e570757372789a4d025320a82bc8eae0eae0e0e12b2131339984d1de79b852681399849ae0af238b938b83a4ce66129905415e1507170739984a641405785c1ca64120578142,
  0x4141414e624ef028a8b93a0ce66129905495e0515171539984a64140579246604de272f049b4a64b20a03bc0a2a0ac28339984a6415257a45a424a64c20983bc8e2ac20e8339984a641525786524a641207781c545c1d06733094c82a4af03ab8c84ccca641307781c54141d268339984a64162578141c642465e424e6612991c82a6af0a81838b94a0c51de099157a7420abbc1301399c4cc615357a155d0268215781de69342a04e66129940904320d9abc2e0e32132212733094c828aef038b838baba0c51de294088abc0ef349a1502733094ca04320d1abd2e49117781c9c5c9e66733094c82a0af1c91c41de13092990481de0507050799a0ce66129905895e172739984815e1507170739984a641405785c1ca64120578142,
  0x2c643121790ca620af029394c8240af2b828b818ab4ce66129905415e5715176139984a641435781c1c1ce628ef038ab1c2c1acc4e0270363798e6721589ccc253231060d5e8523083bc0e13225320923bc2a0a8e16f31097a1615a2733098bbd0b13115798e267338184a6512310c8326af02838a82c0c8c2bcce661357798de6733094c8c416357a1488206f018a9bc2c884acce661357798d66733094c8c41635795c54de4424e661257798ce6612991882a6af039382939ccc25320a02bcaeaec20e733094c8286af2b8293b4ca64130579cc54e661205794c54a64120578142,
  0x92940415e051540892bc2a0a8129912bc2a81125781c552681225795cd5668122578d455a68122578dc1454d5a653221050d5e370515635994c8841435791c5d0228ef0ac85a28132578dd1e4281225795c56028122579cc1ca6412357814142,
  0x48494941e2620af12a4c495e0559892bc82d31257815e624af02bcc4d5eb96208bbc661477a2224af02acc4d5e1580892bc6ae1125784cd4d42,
  0,
  0]

theorem ok2_0 : span 21 table 2 tapes2 0 9 := by
  unfold span
  decide +kernel

theorem ok2_9 : span 21 table 2 tapes2 9 4 := by
  unfold span
  decide +kernel

theorem ok2_13 : span 21 table 2 tapes2 13 8 := by
  unfold span
  decide +kernel

theorem ok2 : valid 21 table 2 tapes2 := by
  intro b
  by_cases h9 : b.val < 9
  · exact slice (b := b.val) ok2_0 (by omega)
  by_cases h13 : b.val < 13
  · exact slice (b := b.val) ok2_9 (by omega)
  exact slice (b := b.val) ok2_13 (by omega)

def tapes3 : List ℕ := [
  0,
  0,
  0,
  0x131050515055094c8260af238a82b84a641305791d1dd45d066652211a3bca2ae060b2170a10a65221105c15e21290a3bca20b3329904c15e53258a8bc0ae3032e901717a66f32698bbca20a12e20e0ec2c159a84a64150579454414166721893cdc284299488441a0579cde5a6532277a0490286f4092050de05290a3bc8e8e8ea20b3289c05e6e159a84a64190579451d451d441d441de6e159a85268129906015e47470551070715070569b05429341204a64420c82bc8ea20b3329904c15e5143510549a04a641405791dc220af03a882a84a6413057814842,
  0x26a6a5221118bca241105781c954228ef02a8839ccc46129905415e571527998a3bc82a2e6c139988c25320b02bc8e4253107791c555d1c1d82723114ca44420b92bc0ecb33107781d441ce6623094c82a0af1492450de27320a0bcaeae521316c116979a665017291d15de075157090780b8491de070780b85827232188a652221088364af3492050de477970883bc4ea11477945c5c220ef0398849de0770b04e462299488841825791d5da5c22aef31b8441de51070731093bc0ec1509c8c453291108304af2383a3a883a383b04e462299488841725781d1c1d441ce6623094c82a0af4b8394c8248ef038490451de415105511ccc46129905815e5797598a3bc8e4e72d3107791d827231184a444625789d0c1ca44220982bc0a4110578842,
  0x415641ce66125378a020af20b0a08a8382a04e6612994882c0af0aa0b0828382a4d02733094c82c0af1292c505e073b338b4bd2292e1421cc8884ef03a0838bbacbba94b84e6723122bbc0b21147781c1e42c239984a652281108441a25791c1c1d841c1c164293409ccc25320b82bc5249105781dd41e425320983bd166716979c425c424241d84733094ca44220ba3bc0e0e0e820ee664107781c2645cdc2723118515de8b808b4bc0ee240902bc0a0ae161210e67231184a652281108441d2579a5a4c50267299a3bc532211779841c5c5dcda5d41dc2823918905de63608a3bc0a0ac2609ccc25329140884220d12bc0e620ec129904c1de47077333083bc0e0e0e2e0ee269b05268139984a64190578641ca641207781c1c5c5c25c6441d84933918511de09308a3bc0e0ac239984a652281108441925791c1c1d858c5c1e4293409ccc25320ba0bc0e320e5320923bc0a0e0ee20a9341204e66129905c15e0705170539984a641405781d051ce66121182bc4e4410578142,
  0x10527573213c815e57570729238a0bcae9246141781c1d66a149a04e66129906015e5757658770884bc8132113bc9242107795e5ce620ef1499c41de610799c8624b350a49025320c82bcaec20eae2eaeaeae524b143785d5c1c1c1e209710a1bcaeaec20eaed21323025213017094ca44220b13bc0eae0f0159a85268139990c25320d02bc86c20eaeaf26264521103bcaeae56821297892286f0b84b8840de65238a0bc0e8312bababababab83b4c08c844ef2bb499049de03510a3bc061242103780c1e21757575717175729293111881de09410a3bc52641417a148420ef3491c505e070788248420ef04c8848c83a04e6612990541de0739193390881de2933883bc0e0ec612ca92934094c8288ef03a1b0b9b85084aef43994505e0759a89429341204e6643094ca44220e82bc524414379a5e6444c21779248420ef3098441de39210abbc0e86070159a8504733094c8300af2ba18383b0c884b282a4d025320a13bccb21147781d0c1d66a149a04e66431184a641a05795c8484206f2b9383a4d027330909415e2743170739984a641405781c1ca64120578142,
  0x195410a1bcae6526902bc0a8112779950224ef1949c40af2bababab9b938455e29240a0bcae12c11597a1e6edda6a1211b2bcd2f2560616a249a04de5e5721d0252262abbc82ae0ad360acd4293409ccca6129906c15e470930893bc8e8e822ec2532092bbcaeae0eaf3399485a6c15924ce66129d02bcae8e1272107781d1d1c5d84a64125779e5a4a442247795d5d1d5d1e270169b0566a149210e6723114885a0af2183ababab83ab84bc84bc84bcb0566a149a04a4c8ef02ab82b4d82b350a4d027332984a641b05781d5d5d5d5e6c549a4522979e4cc45207795d5c95a5444924379049d84206f20a082c4aeaeae8eaeaed2d2266623108c1de4747470329240a1bc0e0f10b83a3988394c8248ef02ab83ab8490451de41170769b0566a250a4d027332984a641c0579c64c8420ef3c938455e474753695112485de374108bbc8ec245107781d1c1c1c1624747732708abc0e8e860ab350a4d026229905c15e431579692910891de4357574741574750a4d0881399c8c4612910a815e57075707432749a04e66129905815e2741412739984a64140578c41ca64120578142,
  0x157576913c815e576541090b480b0bd21599409680ef2cca9ccc24aef284cc4d305795d5ca4a4d24c207795d5d5d5d5e45442d2f02949b0a44930779d56420ef2b94924505e8129083bc0f123a38484acce640ef04b4849de475747574799c85a4b350a4d025320c82bcaeaeae8e0652522590bbcae8e8e8e0e8e0e8e0f103abababab9ca8845de57572922083bcc2a2143790c1c1c1e2575757575757575725294112490de29253318881de0329248a0bcae8312bab83a3ababbcbab49a0a446335791d1d1d1c1c1c1e2175757474757476523083bc8e0e8e0e0e0f121a3908c948844aef23a3b2a8845de693108bbc8e8e0e8e0e0e0f123a3a38490849de470747434160acd4293409ccc25321482bc86ae4ec25221123bc0eae2606c12992bbc8e0e8672c1157791c1dc29342204e67231184a65221107015e57472727434749a04e66129905815e2743412739984a64140578c41ca64120578142,
  0x147633392c905e7960893bd2ac112778ce4c20579e524ce4e227792524ce4e22779e40c4d825320983bc121293366e1497a6cde292f45994525e8bb181813ccc46caf249c8c452279388c4521413bc4e0e93724b1617926042566a14114c82aaef2c93041de7332883bcf26a0aa1411ccd5de69094909959559a8526813998589de6330893bcb2512491082391b4c452279148580af30b0909b948844aef3ac5b085cde7919c98de477593510c2bc7233931bcd2d2c223923bc8e8f729216578d820ef23a3a383c42ec20626522112bbc8ed2526c25930bcea06822910bbcea12a68229108d5de4747470921083bc0e0e0f130b094b4849de272949093bcca7212778a4a424ef3491441de2922083bc0e12728229121bc0e0e0f130b0829b948844aef04bdb4855de691148d5e29268b0bca6f26224921bc1256c217178e4452357894a4c4492437895a4c44924379e49a20ef34b1a08a4406f02948505e0735890d841464a442257791dd44c9042243794de5a5446f239a3bcf252d2c23791cd1de47474747470307885d840e54a442257791d1d948c286f2998845de47470747070707890d262428ef2c9b948844aef23a3a991450de691b410abbcd68215379846f271a3bc4a45143791d1d1d1d1c1e24747270713228b0bc0e864eb350a4d02733094c8300af21818c948844aef1b9a45a5e692910891de436107470743195088bbc8e06e149a11027339188c253291088380af309b045de072707432749a04e66129905815e2743172739984a64140578c41ca64120578142,
  0,
  0x4dcdcd24924179850526dd8222ef04a4d02532310549de34882bc8eaf6ae21497ac4e4326f208d24c327791d5edc9c2b2f4aa4864de511a49864ef23a3a3a381989c8c44c2f10819c8c440ef34c5c8abc8a492f45a94525eb7270acbcf379389c284ef34c38bbccc2492f0dd8b84e6492f5c9c8645e89c4a05014277a270179b85a6c159a85268134933015e4747476965693618896682f23a3a3b4bcb488e4aef3294ac88e4aef23a3b49b041de0707891d1d1d1cc5a4c449207791d1ca48a20ef0b91041de474779793612c81de0707891ca48a20ef2c84a488446af0b91041de4707474747076969696919690b21084bc12d2121213103a3c4e02f370b4d82b350a4d02693093f415e47474747474709392489cbcd27233124cd5e6929391248d5e6929391248d5e476969391248d5e7926883bc0e0f123a9949489046af23c9bc9489046af2389b29489046af2382b294c8248ef23a3ca84948844aef3cbcacc8e48ef03c4e02f370b4d82b359285268131107415e475722883bc8eea44107791c1d1d1d1c1c0ca628ef1ac4e02f370b4d82b350a4d027229e02bc6a4ad2161796414a442247782494250452211abbc120e128229108d5de172289abd2649139785ccc45235785c8a26af0b9144d5e172289abc4a4513579e48e20ef03b1c41272d2d241130c5de0521083bc4e0ec20e6a4eb350a4d02733094c8300af1aa3abb48ba84a44235778d51de56628ef03839ab4a8445de294088abc0ee149a11027339188c253291088380af2383a3839a93a4d02733094c82c0af139a93939ccc25320a02bc4e6910578142,
  0x10503170717419579893bc6293409ccc25322905c15e4147074707074747655908bbc8e8e2a525221113bc524d117781e247470909052b408a4bcb3499cc8e80ef349b0505e4707574799c8584b350a4d0253805791d1c1d1c1d1c1d1d5d1d1d5d5c1e24747474747695909abc8e8ed2b2135791cd5a56426af0383c48e8e0e8e0e8e8e8ed2b2117791de5e5046620379e49226af0b83c48e0e0e8e0e8ef246107791d5d5d1d5d5d5e235074747474747572309abcae8e8eaeaeaf11aab94829485e5e5919881de57372289abcf24513578e55ccc46207795d5d5d5d5d5d5e2172209abcaeae0eae0eaf22a1117781da6b350a4d0273309488320af1a83a5b0445de292910895de3507031b698b4bc5324903bcaeae6a52d3147795c9dc29342204e67231184a65221107015e47574707352749a04e66129905815e2735272739984a641405780c1ca64120578142,
  0x1050715050969893bc62733094c8841505791d1cd56620ef02a3b998449de07599c8c4532910882e0af23838b838b8c8da04e6492f2cd42733092151de4707475161178994c826aef03838a82cce452169b05449339984a740af23ab959084a5e03316109421c8c45221282bc8e8e8ed2f2522112bbc0a2e532092bbc8e8eae8eaf1380b4d82b350a11047339188a442d057814141d1c1d1d1d1ce4956449217791d1c54541e205070747076922883bc8e8ed2f2b22490bbc8f26d21037854541e207470747074729293791c81de4757171757175788151ca594e4dc4e24183bc0a8e8e8ed2f2526f33134c1de57474715150788141c1c9ca442205795d5de54ccc45207789de52466217795de494cc45207795d5c54558625757071565698a3bc0a06b350a4d027229905c15e470769792910895de1507475715475759a4d0881399c8c4612910a815e47574715052749a04e66129905815e2715052739984a641405784c1ca64120578142,
  0x819b9b08c40af3cccc49de4799893bc6c23902bc0ea6b3107781c9c9c1ce46229948844160579e40c8e42207781ca620ef3194a4ca444ef1bbca4c8444ef0bbcccc55de57499c8e0642991082e0af2bab92b09488a40ef2b8b8babab838383c2bc8565e191979790909190989bcdc2b350a4d025320cabbc0f3390c4e02f370acd4293409ccd261d35789c1c1cc48420ef0b91041de65192911481de09793911881de17695912085deb139092bc49117785de5a4d050217785c1c1e20707070921083bcae4410778a55cde462077825e4e44620779a56422ef25a0845de2488bbc2e2e6ec3022790abc0e0f1049c855de570779098bc2e2e44107785cc48420ef0193c4855de5707035799c86270179b8566a149a04e66120e9abcae526215779a5242aef2b8babababbcc4855de0717071799c86270179b8566a149a04e66129e9abc2e0e4a72b233103bcae2eb2966f12978e44924379e56422ef2b9cb29bc9c40ef2bab838383c4caf65213979e52469229abbcaeaecb733312979e62669229abbc0eae0e0f1359a8524733094c8300af0b83b88b948844aef039492c41de5707071b4989bbc69157795c1dc29342204e4623094ca44220d82bc2e67117781c1c1c254222ef24d027330949415e2757172739984a641405784c1ca64120578142,
  0x40cd0242f029894c8240af019cc49de474747411cca4424057814541454e66129905015e0717910319697179b84e6612992c82e8ef038a82a3a39cacacb090262347781c1d84733094ca450221088324af349b8c848ccce4273309114d5e171505474739914089bbd3371113bc0e0ec239984a65228110844192578a5d40e02532098bbc0e2a0a0ec673147781e02232f2b83c0b09027331223bcd269115785584733094ca450221088324af01babda4c824f2f0981c04d05320a0bbc0e0e2a0a126e107781d2628ef1c8384c0b09268131223bc126e1077855849339984a652281108441a2578a66422ef0c8b8c84ba81bcdc2733094c82c8ef238a828384b4c51de391909491ccc266af0383b4d84733094ca450221088344af028b94918415e173924882bc4e72f22490bbc4ed211778255d244620778dd64e44523579e4c822af038a8a83c46a0e0e0ed312117781da4e445207795d5c24842aef2599445de8908bbc0e0e0e0f113a4841de910317491739984a64420a9abc0e2a0a0e6f3314779cc24e661235781c1e66c239984a652281108441a25791c551c141d26813914c82a0af0b8a839ccc252305780c1ca641205784c2,
  0x10565798abbc0a86a113578dc5322982bc0a8e2e5329108c15e47054737908abbc8ed2a411579827339188a042625791c1d5c151d5c5582723114ca04220b92bc8f0664115781544a641247781ce58228ef09acc45de1589b84e0532910882e0af23a383a3a39b9a4455e15609c8c4532810882e4af0bab93bcc41de19798abbc0ecab3147785c5582b339188a65021106095e57328abbc8e4af31477865e620ef23b2bcc51de8550883bc0ef3609c8c453281088304af2bababab83ab8a9a8ab4d82b3509ccca61299064d5e07077917999cccc61447795d5c1c545c55a4b3509ccc25320b82bc2e4b117791c1cd51c545582723114ca04220b92bcae8e1250117795c54a64228ef2bc85827231184a04272579a54226ef1b8a9c8a64130578d41ca641205784c2,
  0x2420a8e0a2ab329904c15e3579882bc8e2a0a2a934094c8284af039a828aa4d025320a12bc8e0e2a0a2ab349a04a641525781d1c541455a6934094c82a4af2ba38a8283c4d268129905495e579722082bc2a0a2ab349a04a641535781c5414552681299050d5e4735051549a04a641435791d5c14552681299050d5e050515154994c84414357814142,
  0,
  0,
  0]

theorem ok3_0 : span 21 table 3 tapes3 0 7 := by
  unfold span
  decide +kernel

theorem ok3_7 : span 21 table 3 tapes3 7 4 := by
  unfold span
  decide +kernel

theorem ok3_11 : span 21 table 3 tapes3 11 3 := by
  unfold span
  decide +kernel

theorem ok3_14 : span 21 table 3 tapes3 14 7 := by
  unfold span
  decide +kernel

theorem ok3 : valid 21 table 3 tapes3 := by
  intro b
  by_cases h7 : b.val < 7
  · exact slice (b := b.val) ok3_0 (by omega)
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok3_7 (by omega)
  by_cases h14 : b.val < 14
  · exact slice (b := b.val) ok3_11 (by omega)
  exact slice (b := b.val) ok3_14 (by omega)

def tapes4 : List ℕ := [
  0,
  0,
  0,
  0,
  0x9a8994884462f1a93839a9cce26120a02bcea52e12792bbc260e7221104c15e57799912c90de7121893bc820e4e4e0ac139984a65221105c15e07053729108945e07712128908945e07437368883bc4e0b0159a84e66129948844190578dd6420ef03839393829ccc2532910882c0af039bac841de953729108945e055329108945e712688abd0245109782d442c2f28cca42ef3482a9c08a44234379a604286f2193c0850de057927291188460af14914415e4105881cdd6420ef029b948844a2f3a83948844a2f39934455e636953291208462ef3883948844a2f02839488440af329cb888e486f3091c50de27277111c90de6922882bc820b138838b93b2c3b0c525e9770894bc0eb3509ccc2532311483086f0bb493a888a486f1bcc845de07379328908945e0703388a8bce6f2d137113bc4e0b2269b0566a139984a65221106c15e170771610739984a64520aa1bc2e860a0e5221128bc866f265121128bc0e870703107789c1604d360acd42733094ca44220d82bc0f2a265221128bc0e6eb2107781c1c66022c6f2182c0566a139984a65221106505e170761690739984a64320aa1bcf2f3322590bbc0eea265121128bc8286f2d1117789c1584b3509ccc253291088320af218b83a8839ccc25320a21bc6ea211579050c1582a239984a641605790c14a641205790c94e66120578842,
  0x10507072743608a9bccaf2c13590bbc06733094ca24320b02bc2eca6e12733094c82886f1294c49de73658992089de41151705411c8c4612994882e0af0b8394c8248ef28bab4a4c8644ef2382a894aca1d0640ef43cbc85e44eaf4ba18c448ef2382a08e67231184a6522890c8340af28a883b290841de759739148855e7531083bc8e868e8e8e0e0a0b134b0845de65072990481de5137254094c81de2920883bc0aa2066e733090bbce6ea12e139188d5de0770882bc0b21411cce4623094ca45121906c15e5151075321083bc860a621077995a50445207789dc4286f13b8845de05099108bbc52451057814162515137255338948846aef23b9b9b088e486f3cb9b8890462f34b4849bbab4c2b090672311488e42717791d1d1da48e286f238282c4a2a26e32a67129108c1de47738108bbce646131791c9c9d0445207791d1d1c1c1416251517332883bc8e6e6214379cdc422ef23a38498841de05474705058945441d1c4d24864220778dcc420ef1bb0845de47472724082bc8e0e060b121c290841de79750938948846aef238990850de5307092490c84662f23a3a3a38490841de0707038815d4dce66121779a52602d2247790d0cc2522890c84a0af2193c455e0507399848460af108382984a64130578842,
  0x82ababab9c90c41de271399c85e6e129905815e5719092990489de0757271339188a65221105815e0747076531099094c8268ef2383abb1c8451de075765908a3bc8eb350a4d0681399c8c453291088380af2b838383ababa3a3a1a3838383a3c412720b0216e131934bcca934094c8a41557795d942d04252f38892486f038383abab83cca270159a4d027229906415e43070707436121083bcae86868686860e8712b838383ababb9b49888a40ef23a38ba490c415e9108bbc8e8e0712bababa38baba394949888a40ef23a383a383a3c4860e12d2d2b23298cc1de47292488bbc2e8e8ec242107791c1c1d1c1e24751072990491de4969397928c86686f03b4cc845de07431361696979b84ca63457791d0e02a249a04e661299488441a05781c1c1e541ca641247781c1da6022aef2383a1b2c0455de470359a852682409cce2633094ca24320e82bcae868e86069340988a641505789c9d0d0ce66129905015e3103072739984a64140578142,
  0x8189a489a40af2bab8a8382b8828aacd427330a2bbd3390acd4249505795c555d5d5d5d5d5da655e4ce62261a3bcaeae4e820b12babab8bb1a488640ef23aba3a394b2b2a889043317791d1d1d041625757574717574747474707070505895c1d5d5d5c5d84a641257795e270169b05669229b82bcaeaeaeaeae16a2139784cca43207795d5ca4a4ca43207795c141d8d8449203790416257575757475769690985329148642407791d1d1d1c958d444820379041625757574717574729072290881de07470707410588e54620ef0bbca489a42ef1c934455e4717695108bbc8e8e0e8e0a0e0e0b12383b88394c8248ef039bac841de030703696099495de470559a85048139984a65221106815e57575747475747474709390791216921411c8c4522892486e82f23a38282c4ae0eae0e8e93409ccc242505789c9c9c14e66129905015e3103310539984a64140578142,
  0x175752311480de2727912c89a60af0b8392934545e072707594990a0c89de69b0566a13998490e0af3a93c4dde27dbbd26120a6de538a4bd2f7b16732914bbdb27317b79ede6e86599d195e49491929884bd0253109782644ae509cce46230ba1bcaeb26825913bc2e5312779e424842f2f3ca4bcbc85cda4d024f2f3cdc2d360acd424b727799526424b227781c9d2d1e26af1a049de0749a490a82391b8c453291088360af039392ba90a49c8e25221203bc124214979d565c506723114501de757579711c896686f12ba9c896486f34bab49081a0ce4622910941de657979711c896686f3aba9c896486f3abaa4b88e44b3437995e5e5c472259a1bc522ac6e23912cd0de25315114481de07885de40d645220779e484dce25221183bceaeaf2e23912cc5de172908bbc7272a22490bbcca72622390bbc524510779d6c544272f1c896406f0490841de0707070789e4a5e5e5e425e4252e5d2e5c2d82b350a4d02a92f41b04525e69b0566a149a04e6612491a90de65395112490de09295112490de7939090539750b6b9749a04e2652f3ab4d828139984a64820c03bcf2f32259113bc0e0e0f2269b0564934094c8300af03bcac841de792119389488460ef3a8484c3dca0ca2452f3cb8924723292d45de75192909cbcea7232948c5de09410a1bca6132e8212979448224998bc1282143782504286f1494b0a889243303782504286f2192a8841de07881c0d6420ef3c90a99c4a4423077a0e5cc4472657a5de415d54d067231148a24260779a5e54dd54d06723114884a0ef1cdaa0854de3111c90deb10b39188825e0909756113419c8c4522290981de65293111c90de25694112080de05293111c90de316329108905e2124081bcf2a2107781e243130379912c89a62ef2092058de79793913912c89a4621298bcf32ee23910bbcea5211779e54422ef04a99888e42ef1491441de2521883bc1242107781c1c1c0e2430909692c881de19755161084bc7322591348a862f3abad8a084e5e711c89662ef21a1a9a99888e42ef21a1a183838381c4424310379e41524c45221193bc124210378648524e25221183bc424314379e56420ef0284a848240ef01a190ca8190a4d027330a0bbc62067330921bc86c159a85268139988c253291088380af32babcb88e44b317781de4854ce25221183bca253221212733094c8441543781cd4862a6f3cbcc89644d317780d940ca4e4dd268129944864161778a54220ef03a190988190a4d027330a0bbc0e0eb350a4d0681399c8c461299488441d05789c1c9c1d0c1d268139984a641605789c9d0d04e66129905015e3103312739984a64140578142,
  0x10507070707412709abc6a4b10378841d0d8414652681399850dde49054389c05a66c6f34d82b350a4d0273309388f482f03838383b4bac089a486f038394b49889042ef029c9489c406f1298a88e442ef13939383c40e0e0e0e8ed243107781d1d1ca5e54472217791d1d1d1e2070707071921083bc5243107781c1d1d1c1c1c1d1e2090909b10b0b2994482612f04b2b2a4d027332984a64174778242424840d02733094c82aaef039c84948844aef0383838383c09a4b350a4d02733094e415e070707075321083bc5243107781ca4ca20ef0498850de2929511c885de27310a1bcc66214379041e243070707476521883bc0e8e8e8e8e8e8e8712181ac841de21132910895de474765228a1bca672622410bbc0e8e8e0e0e0e07121b4b4841de75695919481de4743436932883bc868686868e820712383a49cbc886486f03a994c09a442ef01a19290b4bcd0265357791c1d66a149a04e661299488441a05781c1c844ca4422577a4424a641247781c1d95954281257791c1d0c4c0c0d4281399abbc8e86b350a4d0681399c8c461299488441d05789d0c9c9d0c0d268139984a641605789c9d0d0ce66129905015e3103312739984a64140578142,
  0,
  0x4141c1d041d1dcc9c26af21989282a89ccc248ef24a4c4e0248ef18b4d82b350a4d02733094c9c4520e20bc0e0e0e0e8e0e0ed2ae722410bbc0a520a9224908c5de4747272707881c1c1c1d1d1c1d85e4e44821778148428ef23a39cb4b489646af34ac8455e07891c1c1c1c648420ef238383bc90c41de47070717591888d5e070788242414e59595268139984a641647782424264de5664c26978a40c85268139994c25320babbc0e0e0e0e0f2ea2107791e24c259a85268139984a720af23a3a3a3a3a3b29c9c8ca46af2b99441de653909abc8e8ee67213579a56422af03c46a0e0e0e8e8e0e72ea722410bbcd2ea922110bbc8ef2f2d24110bbc26f2522391abcf2b211578d6235474747474747077521883bc8e0e0e0e6b11a81ac841de2727083bc724a722e12f233944924321301bcca729232903bc5272b23110bbc6a726513578d4d4d4d41c1cd6209092910895de092189abc0e1243135781e5d4420ef039290a3acc4e5e79a4cca68ef14a0455de3559a85268139984a65221106815e07070757190909299488441457781c1c856628ef14a8441de073503175998491de0980883bc6ab350a4d0681399c8c461299488441d05791cd51c1cd49d268139984a641605789c9cd4d4e66129905015e3521032739984a64140578142,
  0x4e48e2aef2b93cc9444d305789c9c0c9d04c5268139984a641605781594a44f22778148422ef039383938393a0b0a4b2a8a4d027330a13bc4a7210779a6c159a85268139984a64f20d82bc0e0e0e0eea42107795c8620ef03ababababab8c819488644ef2bc40e0e0e0e3242135795c8620ef2babababababab8bc4522f366517979e52e6e6c2d66a149a051e5e59a85268132aabbc1317173251110bcb22491abc1252b22491abcae0a4117979d5d502652990515de9b328bcbd6e461177a64a22277925e56449235789d5cc620ef4c9a6c15124d025320c02bc0e0e0e0e4242107795c8620ef0b91441de654909abcca9213578248422ef1ba484d5e3509796128881de7331883bd103838383ab90841de1321883bc2e45107795d5d5d5d5d5d5e2357959083bcf206f2ae62f23899c9042503795d5c8a26af2b9144d5e57572289abcaeaeaeaeae6b11a94ac841de65795919481de5735355735353535575735895c8626af03ab83ab83bcb089bcd6641307795cd40ce40c2495e6d322979a6c3409b909de573569acd4293409cce461299488441c05781d5c1c2424a641257795c1d9595d40e4566934094c82a0ef2bab8390a8818ba4d027330a03bcae6ab350a4d0681399c8c461299488441d05789cd49c9cd55d268139984a641605789c9cd4d4e66129905015e0703032739984a64140578142,
  0x4844d044d205780c54154da624ef189ccc25321905415e074707270515055332881bcb350a4d02733094c8300af04838b838cc4ce6612990555de21312990491de3761218994c826aef03a3949ba8d0644ef0a82a3a3abc4c55de1751a49047339188c253291448641c057814151d1d5c1c5c0de6450672311489242605791d1d1d5d1d1d5c555e2071741093bc8e8e0e0e2f2b36b326134bcc2d22ed350994a65120b2bbc0b1380b4d82b34114dc15e0507070547074747695908bbc2e8e6e4d11578540da4206f440a8e0e0e8e0e0ef25222903bc8eae2eaeae2aaf102a38290829c4a442307791d1d1d1c1de4dc5d64a425248339188a4472138bbcae8e8eae2aaf102b4918415e27792759194a260ef02abbc94994a240ef2bab9484994a240ef2babab8a81c40eae12426ee3132990c8280ef0a838a8281bcb4cca48ef2b81acd4292409ccc253291088340af03a383838294c824aef2b82a3ab8a82a3ab81acd429341a04e67231184a65221107415e4757471525898a3bc93409ccc252505789c9c155ce66129905015e3103132739984a64140578142,
  0x82818392909ccc25320a02bc0e4e0e1212532091bbc060693409ccc45320b02bcd2d2af3329904d5de474773998abbc8e8e8e6f33157784e662aef28926723114ca4512190a415e470707074747474757570707075789a5a5a45d26813998511de47792408bbc0e0ed2f32231113bc72f3157791e451380acd26813114e015e07470707476129083bc8e8e2e7249117791d5ce5e449203781c5e247074707474709693911481de47571757575757891d1d1d5c5d1d1da45ce445207795d5c1c1c1d5e20707656579591c4ca60ef2b8b92445de65796138994a460ef2babb094841de570707070789a5e4d4e265211a3bc12122a4116979e41c15e69338994a641647781c1c1c1c1c1da5e5e671329a3bcaeaf135924d02733094ca44220d02bc8e0e0e0e8e0652107791d1d5d5c1c1c1c0e2470737998a3bc8e0693409c8a64150578dc9cc55ce66129905015e3103132739984a64140578142,
  0x1050305313994c8260af028a82838b9ccc25329105415e470747756109bbcd2863910abd2aae8131913bc7329144864250578141c1dd48420ef23a3a39a83cc84d5e176531148855e47079909abc2ac7021157a2474709691709658179499bc9a5e69b04e6612992191de3739083bc8e8e0e0e8e0a92067330903bd3389c0a02d360a4d02732990ac15e05074747050939083bc8e8eaef213578d51c5cca20ef0aabbc4455e88141c1d1d1d1c9da52445207791d5ce5e44821779a62422ef23a9849488442af0a9bbc840de88151d1e450624ef4c845de4747472757491148d5e3739083bcca2e5221903bc8e0e2a0f1028394914415e579908bbc0aaef211779a5e5a44721778dce426af0b9c84d5e653909abc1242107781c541e2696908bbc0e2e0f63227330934bc2e42733094ca24320b03bc0e0e0e2a0a0f2e6617378de067321778d666d249a04e661299488441a0578d41c1d1d1d1d5d5d2445207791dd4e420ef049084d5e092109abc0e0e6b103b894c8248ef238a8283a48e66129905415e2527882bc2a0e7330948c15e3103052739984a641405784c2,
  0x1212527150531399c4c25320a81bc0a6a5320902bc8e0e2a0a8e4eaed339984a65221105c15e070735476159883bcae2a0a8e8eaeae6b1359a84e67231184a6522890c8441d35781d1d1c141e2624ef1383c4d66a129948844170578141d1d1d1c1d1d1cd5849a22af0ba38aabc44455e88141c1d1d1c1c9d5d6445207791d5d5c5d5c555e2054747477927591148d5e47472157591148d5e5757474715578814dc8620af2b9a9ab4bcac4ca46af2b9a9a9a9a9a8a9ac453626116979e41c5dc666b13294c8641647781d5c1c54141e2626ef1aabbc966a139984a65221106415e0707173998491de074707150547573589b4966a139984a65221106815e355707719094c8268ef238a82abb4d64733094c82c0af39b2b849e46af1a8a9c8a64130578d4d4e661205784c2,
  0,
  0,
  0,
  0]

theorem ok4_0 : span 21 table 4 tapes4 0 7 := by
  unfold span
  decide +kernel

theorem ok4_7 : span 21 table 4 tapes4 7 2 := by
  unfold span
  decide +kernel

theorem ok4_9 : span 21 table 4 tapes4 9 3 := by
  unfold span
  decide +kernel

theorem ok4_12 : span 21 table 4 tapes4 12 3 := by
  unfold span
  decide +kernel

theorem ok4_15 : span 21 table 4 tapes4 15 6 := by
  unfold span
  decide +kernel

theorem ok4 : valid 21 table 4 tapes4 := by
  intro b
  by_cases h7 : b.val < 7
  · exact slice (b := b.val) ok4_0 (by omega)
  by_cases h9 : b.val < 9
  · exact slice (b := b.val) ok4_7 (by omega)
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok4_9 (by omega)
  by_cases h15 : b.val < 15
  · exact slice (b := b.val) ok4_12 (by omega)
  exact slice (b := b.val) ok4_15 (by omega)

def tapes5 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0x44c54d4d4d4540d268139984a641613789d25e426af0a9ab192b0504486f029c0c8532811082c0af0bc894c8246af139392908505e3531390a9bcae8312779247131184a44321382bc6a0e6a6a6a6a6a4ec2117781c1cc44320778d41c1c1c162652109abc0e72c22310bbcaea62e122e8273161785d268139984a64320b9abc0e0e0e0e062e532091abc920e733091abd3390bc9a6c149a04e45190578541c1c1cdc8420ef09839888646af2b9ac0844de4111081de65396111885de27873188bbce22390bbcc2471057894a6444921778848820af13908505e0588541c1c1d948420ef03839888640ef3084a088846af13b4b088c42ef03b4b888e42ef3491c415e659108bbc4244105789c84282f02c42a2ef2107795ce58446235794e4422ef3a98c4e5e9739089bd022410bbc0f732211379c44721779a5a584462357825950444207781c84c443207780c8420ef03838382c42a6ea6f221103bc6ec6e22391abc3273222490bbcb2431197a0422ef3a92441de497111c8d5e69696111885de05694111081de07073110c81de6923882bc0e4244105781c16205210a1bc2e0e2e0ee2120e93409ccc25321905d0de07070707072790b89a6c149a04e661805785c1d441ce6612990510de37377930c90de07377381124855e576517373999c85e6e122283bc0e0e2a0626064293409ccc28a2f2c838bab82a4d02733818541de63053998490de0730883bc0ac249a04e67231184a6522890c8441d0579c584a641207781d0424ef218a82a08e66129905415e151503053994c844140578c414a64120578842,
  0x829390c41de2721883bc0e0e4e6f0a6716579c4e50220af4c502713277a270159a85268126382bc4a2e6222103bcf272a22310bbc12324a8e93149798595d52681399c0c25320babbc0eb322117789454a64122778e414da52203781de62e48682197925e41455449348204c2a4ef09cce431259a852481299348340af18ba8a8294ca24320a23bc060e0ab22e7330944864152779e41504544ce6532910882aaef0b8ab28294ca24320a23bcc60b2a73323914898806f038b82b481c4ca64720a03bc4e42141781c0d64a5e6a337183bc066a0ab3411c8d5de052750a0489de2131881bca249245048139988c253291448441d05781c1c1c1e4c8420ef09a990c8440ef23a39492450de470707074188154cc444207780ca4c4442077826442466c42d66a12697a0d262c2f1bb8566a139990c66174779a5a5c448243781c1c15e5e594a6512190515de070705690959a08e46aef20cce431280acd42924094ca241b05790c1c1c1d948420ef098990c8440ef3ca99888840ef3491c50de69238a1bc2e12e21037825c4206f03a0c40e0e0e0eca42107784d4c864220779854cc444207791d1d1ca48e206f23a381c4f30212178240c9664522618bbc4e4712579e415a66472291310c5e47792408bbcd247117791c24a4c444207791d1c1c0c1d062438124884bc07322910bbc4a4aa64a733239188a444531791c5ca48e22ef23a3848190c8440ef238383a3a0c486f27326f24190cc1de29696139497928ccc44212a1bc8eca48117785d1d1d1d248420ef03838381c4a20e5320923bc0f22125320923bc0e0ef232f2f20f331657a22a14894098a8ef03a18289828ccce42b350a23bcc612b2a2e1171782602b3411c8c2aaef23a381a892682409cce46129948a24321107415e0531093bc0e8e4a71131790526813114c82a0af0194849de0327070749a04e66121282bc0a0e0e0e0a8139984a64150578142,
  0x9291c51de9559089bc4e2712321308680af2991845de3922083bc2a0e260a0e864f01157785566a149a4502a6ef4ce42b35098490c0af24bc9b4c4406f0b9c8b8bb28bc4d82492f03a0858b9b4c8486f0384a4cc2492f2cd429339998c2532611a51de49713698880de599908bbc681277a15642c6f1a049de1715173139984a641427780ca422af139c9989848ef0a9aac8415e1707051587680b2bc12b350a4d026230b13bd3399485a6c15924d027330936c15e073727083bc0a6e522110abc0ab29221903bc4ac67221903bcca4af20a2a82391c4a44255779a54c86422077895e4a504462198bbc4ad2caa22390cc5de79656b28894bcf2a2419989a80ef3191c415e31272913080de27210a0bc0b11b98841de2528083bc4252522610abc8ed249117794c95a5845224198bc8e8e8e0e0e0e0e0b1299ca088c42ef2b848c83ab83c9dabdc08ca905d5e69b05268131abcbcd360acd429340921d0de69652210881de69240a1bc0ef2f2f2720a1762170139984d5de1799c84e6612992082e0ef10949489842af039294441de0705078b80884bc52b350a08e48aef4ce652169b056493409ccc251b0578dd24242f0194841de252908abc124af33228934c55e1925811488c5e0b155111c8e5e133210c81de697929612888e662f1294a888e486f12b4a888e486f0490840de0961081bc4ec2103782584206f02c426a2113781c14a4a44c215791d1da44cc84320779a5a41594c8442190901de4747474707275111c80de4705890da64da44320778e4165ce2252f188a44c331791c5de4e54447217791d841c8842207791c1c1c1c0d0624325034914885de252908abc8e8ea672a22390bbc8e8ec243107781c1c1c1c162470771072990491de3751093bc0f2643107781da6c15124d027330b82bc86c2441077884a4a44c215791d0da584c84320779a5854c4cc8442190901de4343434347470588dc8424ef03c990849de034349a04e66121282bc2612a67231110c9de072705410549a04e66129905815e2103312739984a64140578142,
  0x28e6ea224109bc6a0e6aea71103789e1de6212f249ac8d6281327780da6c149a04a64c20b82bc6af20af2b229130d0de65690959a8502652f58b84465e213392c8264ef1aabbcb489a44ef1aabacb489a406f24a4a493acc5e5e0570a4ce66230a9abc6b3390b4966a149a049a41905789d04a424ef1a9a9a9a9abc82a9a884a5e63591489842403789454a42d2f32bc93a08cc632690941de259728894bcca52a23318c9a80ef348294c88a44c303795da4e263227798c9a20ef03c46a8e6a6a6a6a6a8e8e0e0e0e8e8f1329084d5e6922083bcf2f2f212cb6f6a9340929bccb3390a4d025324105d0de25695112090de492109abc0e9242135781cd44c0c25c2733099abc6b3390b4982b350a4d025328906c15e354b23098bd2606f2d2511449a862f5c91c55de797921912c94452431794c8626af1c90c4d5e652189abcd2431357895a504472437824a5044724378a494c862207780ca544206f14a8840de3588d40ca428ef299104d5e4747692209abcd244135791d1d1d1d1ca48c286f1ac4862642147794ce4c446235791dd4a422ef3c9ca889042ef239491041de470707070743890e4c8628ef3491c4d5e4747655108bbc8e8e8e0e0e0e0e87123a3a3a3c89394c82486f34a0849de47430369b0566a1411ccc25320c82bc868ef272f231921bc8e8686a662117790d0c1c1c1d1c0e227072707274749a04e66129905815e27032743430349a04e66129905815e3103312739984a64140578142,
  0x829a8393819a9abdaca04c8412f3ca4c55de9581b450264ef2cd4293409ccc24c70578d5e5a4c44721778d5e4d5a544722498bbc6aaee64b0ad262e160a4cda6120b1abcf2f2620a366e8e4e2312dbd0168134bc62f360a4ce66d20b1abc12f2c24910bbc0e5248103795ca484232f04b8c8c4c90412f2b83a405c5e13598acbcaed360a4d0453291088306af1a9ac4e02d360acd64a250a4d026d2990744de073507353535353535793579511c89262ef14bcb092442ef2bb49c4c644ef12b1b889c40ef03c46a0e0e6a6a6a6a8e6a8e0e0e0e8f11a83838383a49084d5e5721883bc524310778248426af0392bcb092442ef03839ac46a0e0e0e0e264210779848626af04b49888e42ef1490c4d5e29253218881de29394114880de5129081bc4ac210778d6235070707079321083bcae43107791d1d1d1d1d1cd62357379083bd6a6415379e40ce604d2291310c5e477949098bcd226462111abca6ae622390bbc8e8e0e0e06066b103b491c4d5e972308cbc5206d3026914888862f23a39cb49888e46af29b49888e46af43918425e4141291089a5e6931091761610349211047231148a24321493bc8e8e8e8e8e8f103838383838394c9bc88640ef23b4d82b350a4d027331402bc0e52c2f222103bd026313979e40ce4de04d22913084a62f23a3a9929ca08a44831779e5e5e544722499abc8e8e0e0e0e0e0f11393938183a3a4d02733094c82c0af1c9304c5e032707074149a04e66129905815e3503310539984a64140578142,
  0,
  0x20a064e064e4e4e6e6e6e6e6e262a2038393ac930545e07350587799cc9a5e95338abbcb31161a04c9de59a8526813998498e0af03838383b5c4855de412410880de5121083bc0e276ee212578e4472177814e5646d243794d4da564622498bbc72aed24110bbcf3524815378154d4dc4702913484a06f14abc089846ef03c40e0e0e0e0e4242107795c95a414c504723894884a8ef30bc9c88e42ef349481a489042317794c5da564622498bbcd26ed24110bbc72527131913bc6e72e227103bc0f103838383839090841de1721883bcf24310778948420ef03839bba948844aef0383c40e0e0e0e0e9242107785c8620ef0b90c41de0921083bc0e0e0e6e72e228903bc0f103b481bc8a440ef349292a9909c4a4512190951de79692579411c8a24344779a5a66e2e224b22978c5a564723218892a2ef34cb9904e5e3911c8d5e09792389cbcf26413978e4642399abcf2f2722391abcd252722391abc52d26431103bcae528232103bc2e52a232103bcaec2107781e235070707077521083bc2e4310778e5e4e447217784de4a446235794de5646221779a5e5a482217784dd4a44225779cdc420ef1ac46ad2f210779a40d8d5c84e2522890c84a0ef34bcb490442ef34a9ac8c442ef349c84a48904231779a4e4e44721779d48620ef0490841de070707073588d4945de44220779a40cc494945c85627231148a24321381bc4af2d24110bbc4a6a522112bbce2431357824e4e44721779c48626af0490841de0707070735881c1ca5e5a482217781c1c1c94945d5de6d34090d01de0769b0566a149a04e461805781c1c1c1c9d24a44225778d5c48620ef1a9a9a9a9b81948844aef1b84b888840ef03c44e0e4e6a4e2a93409ccc25320b02bc42526ac236908cd5e072735353549a04e66129905815e3535032739984a64140578142,
  0xab910485e435326093bc86b24c127790d1e55c267219791cad2681269796662a340993bc62d360a4d025326105c15e432741212990489de436931093bc864e060ac2c2e2b31697945e69339988c2a86f4ce42c259a85268129936415e61434343435705652769411c8e252212a3bc86d2a76a9215379445226181bc86aea6caa60a82391c4a44254779a55da45ce2632890d09de49793898c89de571349611449a626f1098c44de89855d0d0d0de49c94c852289abbc86ae86aeaeaeae0f11890850de6979591208d5e73210a1bccacb020a532092bbcaecacab339990c25320b2bbc624214378a49026af2490850de09656114489de43036569799ccc2686f21cce42d3612cd42934094ca241b05790c5c86286f3294b4c2c8ac8844b2f12cc964a2321494c5e79218a1bc524314378a6d4c42aef2488e46af3c90c50de69794911c8d5e17218a1bcd2f2d212b23218884806f1bbca08c8406f3c8bbcac944643037a4de52447235790e24371220a1bcf244143795d5c88286f13ab9c88c46af0b91050de5757575757574388d55c8c286f10ab9c88c486f2bab9104d5e79253214895de57712209abcaeaeaeaeae6b11a8b90c55de79238a1bcaeae43135795c8626af2babababababab9ac4e642135795d5d5d5d5c1d5c5da6c12993082a6af14a4849de57353569b0566a1491ccc25320c82bc6aae52d2f23891abcae6a6a4af262d224908d0de35353535575757889c9c9cd585a422af0aa4d02733094c82c0af2cb48525e793392489de572735353549a04e66129905815e2135032739984a64140578142,
  0x90818182989ccc25320a02bc0ac292115781c15a546c566272f405024c357794d6422af0282c4c50de1359a85267331184a65020c82bc0e6e4b122110bbca20eb22e32c2d33998cc25320b13bc2a6e522610abc0e4e5292532254924c9de252108abc0a4f131437814954273227785d66a141204e67238984a65221107015e056328083bc868686cac22ed224108cc5e4357575757575757882484286f04b28bb2858ca4d024f2f0b849cc425e97698bcbcd349a04e66430944890aef3494a488c42ef03ac92055de696591288a264ef349bbcb0b490b4d02642994482caef03ca819488442af0390908455e05196559a08e468ef4ce452169b054493409ccc251b0578141c1c1c1d848620ef3c90c50de69694911885de39395911c85de0921081bd26d210378dda4206f1bb4840de8341093bd10283838383bc90c41de07792911081de57571757575757898d64242f03ab91850de5769694911890de6979692959190a247417795de5960524242f0b990a45122203bcaeaeaeaeaeaf1029a90841de25275911c90de57578b31884bc0ef2d229110cc5e5757972389cbc129282522113cbc126e12c6c2c22e12d249211047231148a2502190ac9de5757575757881d5de5e41c5e67213998515de0757075769b056493409ccc2e0af0283838383b4bc8bb48904233178a492286f2babbc92445de57575703889ca424ef1b94849de1723083bc0736b3137795e2e026d279785da6252f40d526835779268139984a4a0af189494898462f019aa88415e15050349a04e66129905815e3103132739984a64140578142,
  0x828283838290a4ce66129905415e075326881bc0ea6b212779050d268139984a641605781d94dce263227781c0c14a64120778dc15e40e26532390505de27295890c90de0763998a1bccb3314378e56525c292411abbc0a42a149913bc5263103792681399c8c46129948a24321107015e07070707434357575743070707578995e4e44420779a4e56446217782484286f34b49b8cb2c3a5d885ccd027330a32bccb33909ccc25324105d0de07259908bbc0e126e42411397904aca641279786425e6a138990a641657790c1455956682391a3bc873390c4e04b350a4d045328906c15e43492388bbc07222910bbc0e0ec642107781c64a44320779a5e4e44420779a55d644621778e48e22ef0bc9bc840de3779081bc0e871038393a99c888486f03b190841de25532910c81de09793911081de57575757575703889e24242f30b4bc92240ef30bcac88c486f2bb49cac88c486f34b4ac88c486f2b848cb2cd99045de171709411c8a4512210c84e6af2babab81ababc486f24714379e48e286f2b8b9491c50de575713712910c81de5707070743881c1c1c1d248420ef4590c595e797912090de5757174921083bc0e0e0e0f104bc82bc82bcbcdc293409ccc2caef03b28294c824aef0383b4c8bcb483ccc55de81a850650262abbc0e0e0a620ae73390acd428aef34bcc59b45e5e099199c8624f370aa1bcaeae06b249a09027339184a6522890c8441d0579e4141ca64462291310c5e077b598bcbce6f2d30350a0c9c8aef019c44c5e1549a04e45320a82bca647131780cd544226f0389a044c5e49a04e66129282bc620e06264e9339984a64150578142,
  0x2420a625320902bc2a0a0e2a61299488280af2181908455e05072539893bc2a733094ca44220b02bc0a0e0e0e868686d2d21177995866449235790d95966449235784d8ca44221578848422af0ac4caca9222103bcd22e9222103bccb725110978245d846c2d2681265786486672149a04a648219060d5e0707070709097094481de49313998490de99c85c4d360a4d026228c82bc0a0e4e44105781c5c8e20af138b9c88640ef02c1a4445de4911081de69696911885deb924883bceb3213979e4472357a54a2232f44845de19699912485de3732083bc064211578562050707072923882bc0e2e7221903bc12129111779244420779a5a5a446235781de5e4472177ae4882caf1aa484a5e8912085de539908bbc6eea522110abcea4211578562053921882bc2e4410579966422ef2091c49de698912085de07697911c85de27696911885de7121883bcae922211abc0e2e7221903bc0e125221103bc0e0e0e2b102b890c415e536108bbc441057894e6644921779848e20af13a4bc88e42ef32bcb488c42ef2b8ba488840ef098b9c88646af3c91c50de07070715881d5da4462177ae48c232f2b838b838485a4d024caf0bb8cce42934094c904320c21bc0e0e0e0e0e0f337934d8293409ccc300af0283839a9a938b9c88640ef13b4845de35353535070715885c0c0c1ce5e222ef38b84e6612993882c0ef0b93c0896482f1a828aa48e66129905415e65956113881de070329889bc0a2a93409c8a64150578d49ce661205784c2,
  0,
  0,
  0,
  0,
  0]

theorem ok5_0 : span 21 table 5 tapes5 0 7 := by
  unfold span
  decide +kernel

theorem ok5_7 : span 21 table 5 tapes5 7 2 := by
  unfold span
  decide +kernel

theorem ok5_9 : span 21 table 5 tapes5 9 3 := by
  unfold span
  decide +kernel

theorem ok5_12 : span 21 table 5 tapes5 12 2 := by
  unfold span
  decide +kernel

theorem ok5_14 : span 21 table 5 tapes5 14 7 := by
  unfold span
  decide +kernel

theorem ok5 : valid 21 table 5 tapes5 := by
  intro b
  by_cases h7 : b.val < 7
  · exact slice (b := b.val) ok5_0 (by omega)
  by_cases h9 : b.val < 9
  · exact slice (b := b.val) ok5_7 (by omega)
  by_cases h12 : b.val < 12
  · exact slice (b := b.val) ok5_9 (by omega)
  by_cases h14 : b.val < 14
  · exact slice (b := b.val) ok5_12 (by omega)
  exact slice (b := b.val) ok5_14 (by omega)

def tapes6 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0x105220a1bc2a6e4e2722651637a4624ef0989c88e46229144924321409bc0e6a0e6a6a6a5026121bc6aeaaeb32281193798e22912497a67214193101de07433125409ac89de07073550a04de686f09c0566a149a04e66f3094ca24320e09bccab22ef24f149782c24662681381a4bd01409cce04b53578145d244b2357995d4a66472259a1bce7630211779e44b23578dc149ce4622119bbc4a53122591abcb2e653323912cd0de71414094c89de05797949033b59914925e0579291589bcd66924114ca44220c8bbc82065320901bc4293103795edcc42f2f1bdca3c0c852681319795c25e5651c2d26812597a672189c09e6e149208c922af1a84a04e044ef4ca270159a852681391c0c4522590b415e61732599130985e032131389488462af2b8394455de7929911949a4941778a4a55c14dce4713114884a6af20c094884472f0b849484e5e79519c8ca4d4177894a41c14dce4713114884a6af03948595e810929108995e0779651551994c44d2190981deb5378b9bc2e2642165781c155d22292f0aa48e4713114898427277924a42caf14839484a5e395797391c4c46e2f28d046526a03bc925212979e4ca4d207785c1e458ce4622890d105e65639113081de07898464902e6f14cc89a4c2f3c94829c84dde29913c9464944378a5c4a584e4622890d0d5e79299112490de793929299118ca049443785c1c0dc5a44ce462291448642635795d242c2f12450deb5218b4bd16631657a44492437a2d46212f1cc8892486f34bcb48293a0ce0642910941de8b518abbc0e621697a4449243780c86282f20c4c2524b3227930bc5242eaae9271291448642535795ca64449217785c5ce5e5444521778a5c4286f14b8850de07070707078904a486645026178a414a42caf02c1948844caf1bbc9466528a21bcae12ca53224918c9282ef219c98c45de6565795118c8a62ef21a1a1b2b2a08c640ef21a1a0c4c252533228930bc52424a130a7129144864250778a5a414a5a44ce46229144864263579e595444524379e4e4e54463229a1bc120e26e212267231148a2432131abcd2d2a222921bcd2d2a222921bc4a4aa222921bc724a73224a4e7231148a24321303bc4a4aa222921bc4a431417906295310a1bd724817378a6645121779e4155ca4422397814a4272f039ca9bc946653110c84c86f23940425e9108bbc7247117785da5a54445217780d84c44320778248420ef0383839298886486f03a0c486caea73322892cc5de59380b9bc2a421397885d566242e2f1ca9c48e25228940864271579d4c6272f239885a5e9112485de392388bbc2ed2d2a22290bbcc24214378248420ef038383b290c505e43890d94dce664512598bbc8eb2b2712890cd5de05290b2bc0a5219378e5e4a33291110de578b328b0bd222490bbc2e2ea6a6a22290bbc86860e0e0e0e83110944585e61916139984a64144379e414a42caf3c946486f21ac89a49448642341798de424822caf2ba04585e99c4d46474077995a64247207790d0d1e422f2f0ac0445de210947908bcbd1148a04e06c54379e4d4ce212f3299c425e59394979a4904733218585de4343435124d027339188c25329144864220e82bc2a431697a2cca252f4889242ef03989094c82486f32b89ccc8a24b3177a14962c6f29caacc3d584e6f0192c4542912990544de05619092081de0725638920c985e0325399848c5e6365340b2bccae6ca06f349208e66530b0bbc868682b350a08e67231184a6522890c8441d057924e62449243781c9c1c8224ef2092a0a4d027331184a641705789c950c950c9566a149a04e66160578142,
  0x147471532881bc266e06264ab2121795d8426ef238989c4a04d13918cc45228930924321602bce206062a060a431037a4c88206f18838398988389c42a2a062a062a4210378a564c444203782544262f1caca4896486f3cbca4896486f4a92c4c5e5335881bc820b10a8190989488442af0181899090c84406f2998840de2551098bd6a47135784edd042d2f3081a48a24b2190940de7979794914496606f3c98bca48a24b303789c9ca24b2317814162033908abc0a92512110abc06d242d33228130c55e0313072190880de474735692912490de474747410588dc9664b2217788484206f1bbc9449642af1090840de43535108bbca672822290bbca6c214379948420ef0383838382c406c2113798e14864220378dc4c864220379844c8642203794d4c86422037824244d44632198bbcf2d2d2c25111ccc5e69510a1bc12a214378a48e206f32b2b088e406f04a8850de4105884cc622af0991040de032888abc8e8ea6f2d2c25111ccc5e4b23884bc12a62e52d2ca7231988a45121909c1de474747032951081bc820b121929ba48a242ef1b944455e79218114885de47795108bbc8e520e4321103bc8e0e0e0e820b1218bbcaba884e5e491449662ef3cb4bc89944964321218bc8e2ecaa2117791d1c248420ef0383838381c486126e4a922892cc5de37692892c855e4743535108bbc8e86860e0e0e0e0b1219ba9c490648ef1bbc9449642af23a1a9a8845de9351098bc8686060e060e0b123819bb49449642af0381b4baacd184c6f5ccdc04964d2f09cc562a1347791d1c1504145414940c96672169b04e661603790c1566a149a04e67231988c2532910883a0af23829b9ac455e036123881bc0a86868e0ab350a4d02733094c884220d02bc2a862e86873390c4e024852178842,
  0xa389a888e426f289a9a9a9a9a9a9a90c41de070707310703881524206f1a9a9a9a9a9a84a084c5e757975912c896686f3ab294098406f2bb1bcc89c44b3277814a5444b231795da4206f1ac40a7110378d4d4d4d4d4d495955d046327998bc52d2caea823298c9a80ef32babac2a0c495e912c8a24b403795d5de6445125981bcaeae6253225914496806f3193441de4189a4c8206f1a9a9a9a9a9aa3bab49c892486f23a3a3a3a3c4ea26f231901bc6a6a6a6a6a6ad243107781c2544286f038383a0c406d21037a148426af04b28cac8c643303780c8426af299084d5e57410a1bca642135782504286f04a0850de25295111c80de2923881bc86cac210778d6213310a1bcca43135784c8626af23a3b490c4d5e692189abc8e8e8e8e06128210378d6243692289abcd2a6622291abcd24ae23910bbc8ed243143791d848620ef038383838381c486ca4314779d5a4e5a564a23191d00de47032908bbc7272a22390bbc8e8e0e0e0e0e0e07121a9a884d5e655109abc6a86868e8686868e868607121a3bc9cbc8c6486f23a1a1c9a084c5e43070307030743891c0d5d5c254e44b22892d0c5e0769238a3bc32f65326931bc12d150923bc8e8e06824226064a93409ccc2862f21a0acd4293409cce46331184a65221107415e43434721693111489de0713228a0bc8e0e868682d360acd268139988c25322906c15e31037322098bca2ca5320921bc066206d29335921bc864e93409ccca6129944864190578142,
  0x11521881bc6a8e066a6a064e066e6e2626cf49208e47131988a451281108642d137894c62a2f03929c440de0538881bcc20e93179789820ef03a8829cc40de49150589c04e26aef1ab4b4c05086c343780d66a149a04e66f3094ca24521907015e0549081bc12f2a224128bc0a06627029108c1de21153910895de79093598880de25373910895de29296912c90de39696912c90de53053910895de1979391ac80de53633910895de076159110895e293492080de1969081bcca821037a205388abbc524c161781484c4e25221183bc422a522112bbc0a0a522112bbc0a6e522112bbc42a6522112bbc72aed2cad22892c86806f14b4bc94a08ca4d21a03bc0a4a522112bbc260a522112bbc52f2f2d3026914496806f3493041de2579081bd11b988585e29268b0bc426e522112bbc0a3252d272311448680ef23829b948844aef0283948844aef23a3bcbca4892486f23a3a3a3c46e6216179e49e2c2f1089948844aef10c9948844aef1c81a08a4486f1c81a08a442ef3298845de0921083bc0e0e72ca522112bbc0e0e0f11bbc840de29280b0bc4226522112bbc4af2522112bbc06a6522112bbcf26214378e4e4c66221778a4c4286f1498850de29053198881de65634118c81de05310a1bc86caf21037a24325288b0bc42a6522112bbc8e8ecb264521121bc4aa6522112bbc8e8e8e8e8e06871218289944844aef1089948844aef34bcb092442ef23b490c50de693108bbc8e0e0e0e0e0e0712194b2c488648ef3cb492b4b4c09a4512590d4c5e4753210a1bcd22e6329123bcd2a66321121bc1242143791d1d1d1d1c0e243655353891108668ef14b49c94bc8ca4421a21bc8e8686a662117790c1c1c1c1c1c0e24369618910c91de79537910c90de474343533108bbc860e060e060e0f12383bcb4a4b1bc8ca4721a21bc0e12062a9129108c9de05498bcbc12f150923bc8e8e0e4271141794c949495a6c159a8511de434759a852681399c8c6623094ca44220e82bc0612b2127780d4d84226f248194a84a64f34379a494a442243791d050c4d45950270361a1bc8e86c149a04e67232188c253291088380af1881b0a198a393a4d02733094c864170578142,
  0,
  0x26e44121790c1c0c1c0d4c92262f039292a8acce66134378146545e6b3309a1bcd360acd429340984a04c921790d0c0d1d0d0c0d0c148428ef21a3b28482acc4984a225a13bce6c2113790e24747430343434379533193c90de2965053193c8468ef21a3bc8a859488442ef31b4b88ca5126a03bce6e2113784e24343036579657939188a243407790d0d0de584c65024378dc14a442257790d1ca5a5c45124379a49a20ef09c40686868e8686861242107781c1c1c1d4c9e20ef03c4068e8e8e8e8e1242143795c24c642207795c24c642207791d1d5d5d446320779a56422af21c4068e8e8e8e8e8ea64a522112bbcf2126321123bc8e8ea642522112bbc4a51107790e2434747474747470921083bc0e0e0e0e0e87110a4840de653969110985e79092390880de25392910895de69395918885de6539094911c84606f149c845de0921083bc0e0e0e0e0e0f110a4850de79228b0bc42421437994e4a44225778a425244224378a42524422177994e422ef0490841de070707070707891d1d1d1de5e50449243791d1c1c14a44225778dc14a442257791c5c14545dc414e46229144864262778dc84a44225779248e20ef03c40a26522112bbc0e2626422671319488484ef03ab914495e39033989308a24b41778dcddc6a12577894822aef2b8390a48455e032113032589a4d027330a83bc0701107785566a149a04e67231988c2532910883a0af04b49c8d6406f0b94845de393493080de070369081bc6e52f6f31537a26c1241a3bc4ae6068129904d5de03251760a4c82606f0a8194a89ba4c45de89b04ca68ef10a0440de0760a4d027339190c461299488441c057814c6206f01b09283a0c45de17299208260ef0381939cc4c5e0530881bc4e93409ccca6129944864190578142,
  0x9890c485e4147430347434331652789bbc868e626e63120a1a1a181a1a1a3ab8a93c415e69992889666af21a3ab84b4cc9444b33178dd4e444b237784e241434303034343475765053193c8468ef21a3ababa9b4cc9445125a18bcd24d147784e247470343034343470979311248d5e43477969711c490de473939089bd101a1a1a1a3a1a1a3b2ac84d5e4347195909abcd2b213578dd6426af44068e8e8e8e8e8e8eca92135791d1cd5952426af3ab48455e880d1d1d1d1d1c5c86286f23b4ab9c88a46af23a3ababa88c6406f109144d5e756908abd11aab91450de4747474747712189abc4a43135791c64240dd40c14e46229144864260778848626af0190c4d5e3588d4a5e56447203799415a42c2f2c88e406f2b91c40de712109abccaae4a52ae127231148a24321323bcd2f2ae923190ccc5e092109abc0a4213578148426af049bbaa08c64330378255c25446321981bc064213578d623529590a1bc52b2143790cd4d5a564286f1a9a9a8cba908bb8909c8c4522890c84c0ef1a9ab9ac840de88d51d1d1cd4d51cd4d4d464245c84e4622890d01de353535895d9496645125981bc0aeaea8231914c0de5757696999288a24b40378d49455e45120378145566a12397814e40cc586b350a4d02a4ef098194c8246af019b8bc85224830778d40cd494844c0c95a6c149a04e66163178d45566a149a04e67231988c2532910883a0af1aa492449de3549240a3bc2a0af6f31537a66a1241a3bc533312979e4a442235795c98206f1a9a89a4ccc425e409908c5e273560a4d027339190c461299488441c0578d4d49c9cc4d49c9c0c9da6c159a85268139984a641a05791c856447213782,
  0x22a42121790c549d0c8e22af48b2c8562486f4ce431380921485e050503050343430559098bc86866ed2d32228130c55e373588abc2a8310282a18181a1a1b4ac84c5e93136911c8c5e43657991130855e53792892c855e134188150c0d0c0d0d0d5d5d0d5d5c540cc4282f440a868686868686d212b221118bd2612d221118bc8612d2d32228130c55e65792892c855e15638908abd10289910415e21272910c80de31210a1bc1242143782484286f1a90850de6965795914886662f3c898498ca24234379948e206f03bcb488e406f3c9bb488e406f0aa1c40a264410578849ce444203795d5c1de4a443243781de4a443243795d5d5c0d5c550e2051322082bca6451437895e52445243795c0da52445243795de594245cc6522890d01de57575757155789041de5a4472037995e5a447203795d5c8e206f04bcb0ac8c651317795d5de44c24c65121183bcaeaeaeaeaf102a9910415e29690a1bcae8652d2143795d5d5d0d5d5c540e20527698924495de27272892c8c5e575765656911c8c5e6959098bcaeae06d6481377825e644502618abc062aaf12b81939394496462f18909488442af02ab9204dde373791a8d426aef2bab818281819492c4ce67130a03bcae2ab350a4d02733918cc461299488441d05780d5d4cd6206f0193b4840de05796091c84de15052990495de5715057169a048c5e5760acd2681399c8c862309488560af18ab988a98818191044de031315053998495de2799c8566a149a04e6612991c8360af2b93b2a88485e218118ca248405782,
  0x1212525432543250789acd4293409ccc2e42f01a9b49909a406f20a382a394c8248ef38a0449de3141470540881bc4a93409cce47031184a65221106c15e474343034347433169937911c8c5e6929796558a08ca4d407791c95858d4e44622892d0c5e37137124484de07880d5d1d1cde662aef2ba3a3a39bccc55de25998abbcae93409cce4623094ca451219088380af01a1a1a1a1a3a1a3c9bcb09c4c65234379955d8424e2632910911de4769697965712c4ca50443784ca42aef03c4868e8e8e8eca2ec2caae0a7231148a24321303bc8e8f26cb2652f23911c86862f34ab849c4c642307791d5de5e447203781c5624753218a1bc8e8e8e8e062e7221921bc8eaeae060606af123a3a3cd9944e5e9908bbc8e8e8e0ee27221903bcae0e0e0e0eaf120b2bcbc88e406f03bcbc88e406f2bb0bcb09488e42303799594e55de4722390d0c5e575765171365170939188a451219098d5e57575757578984a5e4286f14bc850de57176907097914884662f2babab8383838381c4ca0e2f3329904d1de47034727998a3bcae0e8e6b3314779966628ef2bababac92681399c8c46129948a24321107415e2149081bcd206f248901bc2e2e124b223114496862f2b8b91c45de69797911c8c5e57575707030703158815e4c847231780d5c0de653213785414a641257795cd44d02262f2b9aa4d027232188a65221106415e3531881bc6ac2e2929340913bc6a260ea67334918bcae4e93409ccca6129944864190578142,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok6_0 : span 21 table 6 tapes6 0 7 := by
  unfold span
  decide +kernel

theorem ok6_7 : span 21 table 6 tapes6 7 2 := by
  unfold span
  decide +kernel

theorem ok6_9 : span 21 table 6 tapes6 9 2 := by
  unfold span
  decide +kernel

theorem ok6_11 : span 21 table 6 tapes6 11 2 := by
  unfold span
  decide +kernel

theorem ok6_13 : span 21 table 6 tapes6 13 8 := by
  unfold span
  decide +kernel

theorem ok6 : valid 21 table 6 tapes6 := by
  intro b
  by_cases h7 : b.val < 7
  · exact slice (b := b.val) ok6_0 (by omega)
  by_cases h9 : b.val < 9
  · exact slice (b := b.val) ok6_7 (by omega)
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok6_9 (by omega)
  by_cases h13 : b.val < 13
  · exact slice (b := b.val) ok6_11 (by omega)
  exact slice (b := b.val) ok6_13 (by omega)

def tapes7 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x20642424206062a62121799544242f099b9b9b8989885244117781c541c14a0206f03848c84b2828acce42d3609ccc2c86f028a828aa4d027330a1bbd3390acd4273309208d082f02a4840de15032908abc2a4a0a9228121bc4aa24a4a92311409c886f24a49bb0a08485e379acc4454037815e5245024378142524502437825e6dc962f2f5aa48595e79911c8d04823282bcca451057814a0286f0282c44a921277ad48c26af24849de2549093bcf29212778952424ef32914415e0329217963370b0bc62733094ca24320b13bd1380b4d82b350a49c15e170705790779696949208e47031144884381779e5e45d945c1ce5d466c566a139985125e69b0526813998490e86f3498b4c08a44834379a495a60452241a1bcf2f2f3325912cc9de05371937814094486692f1b8bbcbc8c81a4d02432f0ba4ce6643094ca2502210649de252808abc4e264f0229120d0de27071741148905e7979797937410b4bd3390b4d82615277a673290b4d82b249a04e66125d82bc8f3213979a5466520378849524502177894a022af1b92bccc89e4b315785c1c944cc451219a1bc0ed2822210bbc86860e0e0e0e0b131b1a8cca482f12929290b49245021a0bbc4a5011578dc95e6644f2598abc4a0a72723110cc5de09076113511888a43417781c1e1d84226f04a08c44421a0bbcf252a222921bc0e526221903bc6a0a2ef2f24a067231148a24621909c15e6122882bc4e4ea222921bc4e431057816213410a1bc6e6e2a44151788662b15110d085e792808abcd26e6e0a42f2d26f0239188a4512410c8502ef34b4a0888486f5a918415e071313411888843443781c14dca484241595047231148a2442190a05de69694111090de69694111090de79072779270339188a4512190981de6922882bcc244143789c8620af02c4864242922810bbcf25011579a495e604522418bbc2e72f2a22290bbc0ed2822210bbc0e42107781c1c1c1d948620af02c4862e6e922810bbd2ec212578a022af3292c08a442ef0b9cb0a888a42ef34b4a088842ef21838383838382c4870b321797814a0272f3c9bb0c0e04c22892549de792808abc6ef2f3322792cc55e4379175317251353611c8c4522890c84e4ef3c838bbcb4899c8c4522890c84c86f21a18cb290b090829c8c4522890c84c0af21a19290c415e05885c1c5c9dc41ce6612990510de792808abc0e6ea2127781da6c15124d027330b82bc6eb273322792cc55e0771212990481de034908bbc0e830ece165791e26272f12c0cd061327790c1566a1411ccc253291088320af01b49488844ef038b940455e070720881bc820ab350a4d026229905c15e2725310539984a64140578842,
  0x1435743213521081bc06a6aeae6e6e2626a249208e46c31148a250231108642d1378d41cd41cd41cd41c9c55942d422caf13bcc595e90a8506654357925966721257784e672169b0566a139984a64822907105e570305691388d5e5757575757577575796913c96606f3abc93c96406f2bb4a994b489e4b30379a490206f20c4f2c2f2d2b350a4d028aef2bb4bac8964406f02c894c824aef10989488444ef34bcc8964406f2ba0c89a6c15924d025320c02bc8e8eead20aea733094c828aef23babcb489644ef23aba3abbc82bcb4a4d027330a2bbc8f3390b4982b350a4d025325906c15e57575747052908bbcae8e8e8e0e0e0e0e8312bababababababab8492a888c406f029884d5e5761228a1bc12c2107790625757574747571365311088d5e474747474761220a1bc83121ababa3a3aba3b090841de070707070741890d4c8628ef34a9a9ac8c445335794d5c95c4722918bbc8e868e860e0e0e0e0e07121ababa3a1a1a3a1818381818183c486068e0e62425320923bcd282127781d0d0da6c159a8504733094c8320af01a381b4bcc8964462f03a3a381a090898192a4d027330a18bc8682c159a85268139988c253291088380af01a3838290849de037926098bc0e828ec159a85268139984a642905780c0cc6206f2093839b82b05268139984a64170578142,
  0x127371541089bc6f12311308a826f029c455de35073507350538881bc4e4a711577904541414152681399c4c2aaef44da6c159a8526812993c97426f02a4840de0513511148d5e03312910889de21153910895de69058114090de21373910895de7929311388d5e69716914090de75692792c80de53053910895de19653910895de19073908bbcd2f22792cc0de35032910880de3141081bd13284b298c89cc5e5e0b870b79b85266e2f09b4d82812993c8c41735785da4954ce6612990515de79298134889de65798134880de21312910889de65698134880de37756913c8d5e65698134880de8134966a149a04e66180578dde42c6f14bcbc896426f1089948844aef02b4baa48c450335791c1454a4422577984a4c450235791d1ce524a442257791d1d1d1e2377908bbc0a6e512112bbc4226522112bbc8e7242a23910bbcd206822910bbca652622891abc0e0e8e0e0e0e8f1019c455de296909abc4226522112bbc5212923111abc52a6723111abc12ca6222921bcc2621357824c420ef04929888446af0498841de25034118881de17292911880de0961083bc42821037a24325132890895de21532910895de474765932210890de05532910895de47474747474743890c944ca24225778844ca442257791d1d8484286f04a99888a42ef038383838383a1c48652a71221923bcd2a6a6b231114cd5e795353491888a66af23a1a998850de43434743474303890ca584a5e44f25998bc4226522112bbc8e8686a6268229118bc0e060e0606060f12181a383b098849de0313132890895de4769b0566a149a04e662805791c0ce5a604d2231781ce5a604d2217780c0da4206f01a99292b4d82b350a23bc860eb350a4d02733094ca44220d02bc8e0e4e0e0a4aa227913bc0e8686b350a4d02733094c8300af01938198a19893a85268139984a64170578142,
  0,
  0x49cdc0c4e24622610d085e4703070307470528098bc8e92a20aa293409ccc288ef18c4da6c159a8526812792c83442f01abb2829889c42343780d1d1c0c860de4292f2b9c8d048331789da55c0d6645209a3bcae87022611bbc8ecac2924ac6b349a04e661527784de6e169acd4293409ccc4612993883a0af329493c545e650b228b0bc0ad32293409ccc25327905d0de5757050979b84a641447791d1c84c4a44222779249e2a6f2bc4984462f238591458de5709590389309065221281bd12612cd4293409ccc300af23a381b08ab2a48c450343780c0d1d4c14a442257784c14a442257791d1de55d4e24c228198bc7286522192bbc72721137a24703034765132139188a2686f01a383838383a990ac8c446af0383c4068e8e8e8e8e2662143795cc420ef2b849888440ef23a3ab81a88c440ef1bb0841de754908abd11aa3a3a3a3a3a3a9bc9488846af32bc9488846af23a3a9bc9488846af09909488846af1ac46a8e8e8e8e8e8e0e0e0e0e0e0e6b11a92abb488a486f1c9091884406f14ab92b4904523177825e5646221778d55cc426af1a9a839a839a83c46a8e8eca62522112bbc8e6a8e6a6a0e6a6a0e6b112bcac8c442ef03a39aa39a82abb4d0248ef1ab4d82b350a4d027230c02bc4e0a522112bbc6a92af1261101bc6b6ec3163795e24c220378d40c14941c5cc5a6c159a84c2a82f1a8aacd4293409ccc253291088340af2b84988a44aef1a939a939a9a9aacd4293409ccc25320c02bcae4811778d49cd4d4d45cc226af2cd4293409ccc24470578142,
  0x8981909889842321791d1c0d0414e2206f238982c8b083acc58de27798abbd2159a44ca886f18cce42d349a04e6612992083482f20b193040de03474703474765796599288a066af23a3a9ac82cc94450331794dc4226f3aa0840de8895a5a5e48645268139984a641647791d1da55c14551ce661257781667212992082a8ef10989488444ef34abcc944462f20c9ac8505e9934d82a249a04a641805791d1d1da5a55de596672179b84a6a8ef28b0b089644ef2381aba3b0b4b4b4a4d027330a23bcaf3390b4d84b350a4d025325906c15e47030303032109abc068e8eae8e8eaeaf26d21357a2034747474747474757093110890de4747572289abc6a51147784d2426af448e8e8e8e8e8e26626221121bc8eae8e8eaeaeaf11a9890855de4747474747092109abcae8e8eaeae6b11aab90c55de25795911880de5723081bc520aae0642f239188a44253178d55cd4d55cd55cd55e235474747353547353565051565210539188a4512190981de3535573588d51d1cd55d5c85c5e6612990511de4735353569b0566a1491ccc25320c82bc6aae6ad2af3251101bc6aaef2f2d2c350938d5de354369081bc06064a6a42273390acd429340b2bbc6aaed359a852681399c8c253291088380af1aab9a9894849de350979081bc6a268113178d5a6b350a4d0273309488320af1a939a939a8993b4d268139984a64170578142,
  0x286428687123114498842f12a39292a382a3cce431369b04a65172178151c0d24a022af028182a392a0840de59a85268139984a65020c82bc8ea682127780d1c0d1c145da5848566a13894c82a4ef44e02d360acd4282705791d945d945ec6262f2f2cd42733091151de4703470561618994c826aef01aba3ab838b82a8a4d027330a23bd3391485a6c15124d02733092ec15e0503030365570521572139188a45121909815e47474757474757575788151d1d1d1c5d94c451243791d1d4c649425a452231090c5e4747532808abc2e82115794da4206f440a8e8e8e8e8e2e0eca72622914484886f23aba3a3abababc40a8e4e4eb222901bc8e8e8e8eaeca122e62291448480ef2ba3a3abababc40aa64310578949da446203794c8a20af2b9283a98bb48a44621218bcaeae2e126228903bcaeaeaeae07102a3a3a3a3a3a3a3abb2828ab290829c8c4522890c84c4ef018181abc48e060a0ee31329904d1de4703475769b056493409ccc2e0af2b81848282818a9045e5e172169797199b4d827332984a6512190691de3141081bc060a16651797965622d2f18c44d061327795c5566a1491ccc253291088320af2babac9404c5e0353355389a049068ef028aacd4293409c8a641705789c549c0d268139985015e0303133581188a248405782,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok7_0 : span 21 table 7 tapes7 0 8 := by
  unfold span
  decide +kernel

theorem ok7_8 : span 21 table 7 tapes7 8 3 := by
  unfold span
  decide +kernel

theorem ok7_11 : span 21 table 7 tapes7 11 2 := by
  unfold span
  decide +kernel

theorem ok7_13 : span 21 table 7 tapes7 13 8 := by
  unfold span
  decide +kernel

theorem ok7 : valid 21 table 7 tapes7 := by
  intro b
  by_cases h8 : b.val < 8
  · exact slice (b := b.val) ok7_0 (by omega)
  by_cases h11 : b.val < 11
  · exact slice (b := b.val) ok7_8 (by omega)
  by_cases h13 : b.val < 13
  · exact slice (b := b.val) ok7_11 (by omega)
  exact slice (b := b.val) ok7_13 (by omega)

def tapes8 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x2c64e1517964ce46243790c84dda420af32b8d8446ef0181909b8989b45447237188a4512290c85426f2b9298c9646ef0382ac93c8844ef039291845de07052527924945e074322093bc0e0a2a820a0a2b3390acd429340b21bcb32ab26a26d31417a672179b8506a4ef4ce42f370b4d82b3509ccc24622602bc6e82115780d84a44223579e40cc4e0522119abcf2ea432227924d45e6975797527590b4bc82391b89c4550379e5e4959644b22792510de7579690515391c0c4522129abcf2f252b227924d0de750757491188a5e630527391c0c4522129abcd2e24ef21737814c42caf489644f24a21bcd2260e6f1617a444f249a1bcd2e20e7211778a644b22792510de35032910880de4188c50422af3ca082a44a442335781484c4e2522119abc12ea3242426e7238988a4512131abc42eaae0a2a7238988a4425357885d55c14dce4713114884a6af10baab828a9c8e262291094d5e717965056505391c4c4522190985de2929754118c9a60ef1494baa88c64d30778a595e5846326983bc0a43163798d5d84252f388c64d30778150422ef13441de61039118c81de88940dc4722437945e5e644b224993bc42ea42422e427238948a2432131abc0aa2424272311448686af348290b4b88e45123a21bcea42d2722891cd0de75690571691539188a451219098d5e69797169711c8a24744379d58415d4a49ce46229144864263579a5d5d5a5c4722891d10de69797969711c8a24744379a4145da5c4722891d10de697169711448e686f3a8bb88e4486f446ed211778a5e54c9e2d2f01b4b49a2a228911485e752171572138948a2432129abceaea42d2e2391448e82ef0b94845de39695111485de69693110c85de0775750575692739188a451219098d5e0707070741880dcd648221578e49485d644b22792505de752121572138948a2432129abcd24ae2e239144c5de69655111490de39395111485de69693110c85de070709655111490de0707070788dc4e646324179e40c0da48522522890c84a6af3a90baab909c4a451219094d5e75690375692139188a451219098d5e69693110c90de69693110c90de75090575610339188a451219098d5e69693110c90de75693175692739188a451219098d5e69693110c90de63633110c90de21253110c90de61218a1bc83121b2bc90c89644f31779d44c85e4e44ce26229144864263579a5e5e5e5c4722891d05de434369693110c85de07070707070741890c1424a442229780c0da44d22522890c84a0ef3cb289bc8c64434379e5940dd5944ce46229144864260778a5a40ca5a44ce462291448642607790de5a415e58524e462291448642607790d946595d585940c9d447231148a2452190a0d5e4343434343890cd486272f12934565e0969912c89e4941778a4e4e5e463229a1bcd2ea52d2e2391448e82ef219cb0a888a42ef34b49888642ef03838383838383c486b2b11097815a644b22498bbcf2ca72f231918d0de69797969711c8a247417790d0da5a4c443217781c1c1c1c1c1c1e2256908bbcca0a511097825a644b22792505de57230b2bc06aed211379e463239a1bcd21242d2e2391448e82ef21a1a9829888642ef038383838383a0c48686d2e6d2e23911cc5de071522084bcf2143781c0d84a44223178141ca6412437905044c55422e6f204dc486f21a0b4d82b350a4d027331184a65222907415e21532891c85de0703093192490de432727310559a85268139984a64180578142,
  0xa1a99ba08a445305781c1c1c1c1c1d0c9c26af1b8383849a84a3b4d82b350a21bc4b011437a270179b8566a149a04e6612310f015e0707070721533910895de070779397913880de7527081bc12a214778258428ef2b93c4a5e33881bcf312103791e207070707070705152910895de173108bbc520a528229114c5de05252910895de13632910895de29393969813489e49403798544282f12b0840de881c1c1c1c1c1c1d1d1c1414a442257791d1d1d1e20707070707070707074707070747881c1c1c1c1c1c1c1c1c1c244d0452247781c1c1e20707070707070747474747474743890c944ca24225778844ca442257791d0d0d0c1c1c1c1c1c1d1e2432937791388c5e070707070703070303070343881c1ce5d5e5a604d2279250c5e0707070703030703030307890c4d24a2422577994a5a604d224998bc8e8686a6ea8229118bc0606060e060e0f1109c44c5e3717791388c5e39292939813489e49431791d0d0d84c422ef018381818381a3c486d30211379d48a272f19c4c5e47434353230a1bc0606060e060e07103838381b993850de415319531979b85a6c144779a6c159a85268127390bc4e42121782,
  0,
  0xa19b8aa488a42305781d448822ef0383a0b99384d5e4335050553190969b0566a143578c6270179b85268139984a64620d82bc060e0e0e8e0e0ed22e722210bbcca0a4e21123bc8e1212aed24111cc5de097527894bc72a233938cc5e57810a3bc2f1038383838383a3b09c845de65052790891de4747795705697118ca24d40778dd85c44e2137884c620ef448e0e0e0e0e0e0ea6f2722210bbc120a922110bbc8e8e7326d2d22891ccd5e95572910c95de134908abd123838383838383838383838990948844aef0383c40e0e0e0e0e0e0e0e0e0e0e0e12ae069222908cd5e07881c1c1c1c1c1c1d95d4e44421778948428ef23a389bc9488646af09929488646af1ac46a8e8e8e8e6a6a6a0e6a6a6a6a0f11a83838489a488448ef039a839a839a9a9a9a9ac46a0e0e0e0e2e06b231148c5de07073507353535073588d51d1d1c1414a44225778d51cd41cd4d4d4d4d622738883bc82d2aec6d2f2319448e86af0289948844aef1282948844aef1a8b9c845de3507353535350788d4262428ef04bc84d5e09690a3bc12b214778d45c8c26af1a909b988a44aef1a9a9a9a9ac40e6a0e6a6a4e13578d4d524d42415e6e169b04c6aaef34d82b350a4d024e71378142,
  0x50d5d6445205791d1c1d648a22ef23ac9904d5e07532709abc0a0a0a0aa20ea33390acd429340b1abc633390bcdc293409ccc25323106c15e414107074707074779410abbc8ed2e6aef23111cc5de79710abbc2626921417a2410707070707074765795911485de474757576939992889e4943179a49a28ef09a48505e891c1c1c1c1c1c1d1d5d1d1d5da415e664a22498bbcaf123838383838383a3aba3a3ababb1b484d5e891d1d1d1d1d955d6445235791d1c4c14a442247791d1da55d644523579a4a028ef09ac84d5e891c1c1c1c1c1c1d1d5d1d1d5d5d5e2352909576924888606f23a39a9aa39aab9a9a9a9aabc46a0e0e0e12427221123bc6a0e6a72eab22290bbc6a6a6a6a6b11a8383839a92ab948864aef039aab9a9a9aab9ac46a8e8e8e6a6a8e6aae6a6a6a6a6b110a48505e7923883bcd2c662f2f23898c8e86af2b9a9aab9aab9a9a9a9aabc46a8ed2f2135795cd4d4255dc5244622198bc6aae6a6a6a6a6b11a9a839aa49904d5e350735253089abcd360acd4293409ccc244905791c9d6445213782,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok8_0 : span 21 table 8 tapes8 0 9 := by
  unfold span
  decide +kernel

theorem ok8_9 : span 21 table 8 tapes8 9 12 := by
  unfold span
  decide +kernel

theorem ok8 : valid 21 table 8 tapes8 := by
  intro b
  by_cases h9 : b.val < 9
  · exact slice (b := b.val) ok8_0 (by omega)
  exact slice (b := b.val) ok8_9 (by omega)

def tapes9 : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x103133110c84de3507350735352689abc82d31357945a6c159a8526812690604de35353535353535293108bbc526e4a8229110c5de095765511c88a62ef0482ab94b0924502320bbc1252aee231130cd5e050359114905e93390a0bd10a9a9a9a9a9a9ab893c4d5e3565297965511889a4340779955ca584922318bbcc6060a62157798dc4622690d0d5e571703811348660ef0198c505e88d4d4d4d4d4d4d5c4a026af1a94bcbca88e45131779a5e5e5a584922811905de695769611408c686f14b881b08a043341780cc6282f446a0e6a6a6a6a6a0e6ad2f2f2d2a2391448a82ef03838383c46a6a6a6a6a6a6a0e6a0e0e26ca8229110d0de07070788d4d41cd4d4d4d4d4d424c420ef32a0841de05253110c90de6561083bcca631417a2435769083bc12b210778852420ef21a183b2b29888646af21a1a1b4849290b0b0929290a8ce46229144a0442190a505e4343881c1d642aef29abbc5444f307781c1c1c1c1c1c1c1c1c1c1c1e243395739813489062ef3cb29cb1bc8c44521a21bccaf2f2c249140c5de69217969511c8a245435790d8486286f038383838383a1c48682a217378e55de5e2a22893501de391765611408c66af34bcbcb4b0924502321abc86720ac28229110c5de65220a1bc0e0e0e0e0e0e871109c4505e5761138911c8660ef0390c4a5e214905791888e4340779a55da584922318bbc8686a60a622190bbc324a32d24a0a2e420a92411c8ca62291448642927781c1c1c1c1c1e24309616911889de0905297918890686f02b49ca48c446327790d0c14c422ef0383a18383a083c4860eb24d143781dcc9a286f13a9a483a5b1a04e6683657944162701789ccc6a4ef34d82b350a4d024d72178142,
  0,
  0x2420e0e0e0e4ee64d135781525a6286f34d82b350a4d025326c10bc0e820e0e860e0e0a721177814549e272f2bac8da45343790da58ce442247782504a5c462261a1bc6a065221110bc871038383838383a1b293c50de4305032910891de395757692088c62ef348182b4b88c45126a03bcaec6d30228934c1de134908abd103838383838383b094050de434313032910891de396557691408c66af4aab948864aef21c40e0e0e0e0e0e0e0e0e0e0e2642522112bbc0e87103838383838383838383838383a8855de535771ac88a60ef21c4c6e2107790c85d4a442247790d0d0d0c1d0d0c850420ef04a8841de5761083bc42921157a2356569083bcca2e7221921bcca921077824e420ef1a9a839a9a9a839a9ac46a0e0e0626522112bbc0e6a0e0e6a6a6a6a6a6b11ab49b9448448ef10909488448ef14abb2b490450317789cd4a44224778d5c48626af039a9a9a9a839ac46ac66e5121123bc42265221123bc06265221123bc52ae52b231144c5de05052910891de172209abc0e6a6a6a6a6a6b110a48455e576317891448e60ef3198b1b4bc8c45123a1abc4e26522112bbc4a0a522112bbc6aa62e722190bbc0a0a522112bbc6a6a6a6a6a2b11a8281a889e482f04ababbc8c448335795c9cc452257795e54c45225778d424e422ef039a9a9a9a9a9ac40e6a0e6a6a4d13578d4150c250d5da6c159a84c6aaef34d82b350a4d024d71378142,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0]

theorem ok9_0 : span 21 table 9 tapes9 0 21 := by
  unfold span
  decide +kernel

theorem ok9 : valid 21 table 9 tapes9 := by
  intro b
  exact slice (b := b.val) ok9_0 (by omega)

theorem cover : covered 21 table := by
  intro a ha
  change a < 10 at ha
  interval_cases a
  · exact ⟨tapes0,ok0⟩
  · exact ⟨tapes1,ok1⟩
  · exact ⟨tapes2,ok2⟩
  · exact ⟨tapes3,ok3⟩
  · exact ⟨tapes4,ok4⟩
  · exact ⟨tapes5,ok5⟩
  · exact ⟨tapes6,ok6⟩
  · exact ⟨tapes7,ok7⟩
  · exact ⟨tapes8,ok8⟩
  · exact ⟨tapes9,ok9⟩

end
end N21

end RookTree20

open RookTree20 in
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn lo hi p hp
  have odd := hn
  obtain ⟨k,hk⟩ := hn
  have pc := central_of p hp
  have hl : 3 ≤ n := by omega
  have hs : n ≤ 21 := hi
  interval_cases n
  · omega
  · exact solve pc N15.grid N15.checked odd hl hs N15.cover
  · omega
  · exact solve pc N17.grid N17.checked odd hl hs N17.cover
  · omega
  · exact solve pc N19.grid N19.checked odd hl hs N19.cover
  · omega
  · exact solve pc N21.grid N21.checked odd hl hs N21.cover
