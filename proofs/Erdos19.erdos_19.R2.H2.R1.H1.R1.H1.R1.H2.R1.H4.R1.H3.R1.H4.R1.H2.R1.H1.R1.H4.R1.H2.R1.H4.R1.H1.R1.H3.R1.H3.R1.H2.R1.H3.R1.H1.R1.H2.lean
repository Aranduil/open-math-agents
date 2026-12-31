import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! A free pair cannot end at an assigned neighbour of x when the fixed color is used often. The thirteen large blocks have no proper six-coloring.
A search over partial linear systems on twelve points, which is written with
machine words and evaluated by the kernel, shows that some points then lie on
enough large blocks. The search is proved sound below. A stored state lists the
blocks seen so far and the points whose blocks are all known. The rest is
degree counting in the core. -/

section
namespace C00Large1

def TZ : Nat := 0x10201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010801020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020107010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201090102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020108010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010a010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010801020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020107010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201090102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020108010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010b010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010801020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020107010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201090102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020108010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010a0102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020108010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201070102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010901020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020107010201030102010401020103010201050102010301020104010201030102010601020103010201040102010301020105010201030102010401020103010201080102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020100
def TP : Nat := 0xcbbabaa9baa9a998baa9a998a9989887baa9a998a9989887a998988798878776baa9a998a9989887a998988798878776a9989887988787769887877687767665baa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554baa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443baa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332baa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343329887877687767665877676657665655487767665766565547665655465545443877676657665655476656554655454437665655465545443655454435443433287767665766565547665655465545443766565546554544365545443544343327665655465545443655454435443433265545443544343325443433243323221baa9a998a9989887a998988798878776a9989887988787769887877687767665a998988798878776988787768776766598878776877676658776766576656554a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332a9989887988787769887877687767665988787768776766587767665766565549887877687767665877676657665655487767665766565547665655465545443988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343329887877687767665877676657665655487767665766565547665655465545443877676657665655476656554655454437665655465545443655454435443433287767665766565547665655465545443766565546554544365545443544343327665655465545443655454435443433265545443544343325443433243323221a998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def ONE : Nat := 0x800400200100080040020010008004002001
def ctz (m : Nat) : Nat := Nat.land (Nat.shiftRight TZ (Nat.mul 4 m)) 15
def pop (m : Nat) : Nat := Nat.land (Nat.shiftRight TP (Nat.mul 4 m)) 15
def bit (i : Nat) : Nat := Nat.shiftLeft 1 i
/-- Spread the twelve bits of `b` to the lowest bits of twelve fields of width thirteen. -/
def sp (b : Nat) : Nat := Nat.land (Nat.mul b 0x1001001001001001001001001001001001) ONE
def row (D i : Nat) : Nat := Nat.land (Nat.shiftRight D (Nat.mul 13 i)) 4095
def sq (b : Nat) : Nat := Nat.mul b (sp b)

inductive St
  | bad : St
  | mk (bl : List Nat) (r D n q s : Nat) : St

abbrev Go := List Nat → Nat → Nat → Nat → Nat → Nat → List St → List St

/-- Run through the set bits of `m`; `g c rest acc` also gets the later bits. -/
noncomputable def bitsLoop (g : Nat → Nat → List St → List St) (acc : List St) (f : Nat) : Nat → List St :=
  Nat.rec (motive := fun _ => Nat → List St) (fun _ => [St.bad])
    (fun _ ih m => Bool.rec (motive := fun _ => List St) ((fun c => (fun m' => g c m' (ih m')) (Nat.xor m (bit c))) (ctz m)) acc (Nat.beq m 0)) f

noncomputable def topOf (n c : Nat) : Nat := Bool.rec (motive := fun _ => Nat) n (Nat.succ n) (Nat.beq c n)

def put (go : Go) (b : Nat) (bl : List Nat) (r D n q s : Nat) (acc : List St) : List St :=
  go (b :: bl) (Nat.pred r) (Nat.lor D (sq b)) n q s acc

noncomputable def fresh4 (go : Go) (p : Nat) (bl : List Nat) (r D n q s : Nat) (acc : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (Bool.rec (motive := fun _ => List St) acc (put go (Nat.lor (bit p) (Nat.shiftLeft 7 n)) bl r D (Nat.add n 3) 0 s acc) (Nat.ble (Nat.add n 3) 12)) acc (Nat.beq q 0)

noncomputable def fresh3 (go : Go) (p : Nat) (bl : List Nat) (r D n q s : Nat) (rest : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (Bool.rec (motive := fun _ => List St) rest (put go (Nat.lor (bit p) (Nat.shiftLeft 3 n)) bl r D (Nat.add n 2) q s rest) (Nat.ble (Nat.add n 2) 12)) rest (Nat.ble r q)

noncomputable def close (p : Nat) (bl : List Nat) (r D n q s und w : Nat) (rest : List St) : List St :=
  Bool.rec (motive := fun _ => List St) rest (St.mk bl r (Nat.lor D (Nat.lor (Nat.mul und (sp (bit p))) (Nat.mul (bit p) (sp und)))) n q (Nat.sub s w) :: rest) (Nat.ble w s)

noncomputable def last (go : Go) (p : Nat) (bl : List Nat) (r D n q s und : Nat) (acc : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (close p bl r D n q s und (pop und) (fresh3 go p bl r D n q s (fresh4 go p bl r D n q s acc))) (St.mk bl r D n q s :: acc) (Nat.beq und 0)

noncomputable def skip (go : Go) (p a : Nat) (bl : List Nat) (r D n q s : Nat) (rest : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (go bl r (Nat.lor D (sq (Nat.lor (bit p) (bit a)))) n q (Nat.pred s) rest) rest (Nat.beq s 0)

noncomputable def quads (go : Go) (c b : Nat) (bl : List Nat) (r D n q s m' : Nat) (acc : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (bitsLoop (fun e _ acc => put go (Nat.lor b (bit e)) bl r D (topOf n e) 0 s acc)
      (Bool.rec (motive := fun _ => List St) acc (Bool.rec (motive := fun _ => List St) acc (put go (Nat.lor b (bit (Nat.succ n))) bl r D (Nat.add n 2) 0 s acc) (Nat.ble (Nat.add n 2) 12)) (Nat.beq c n))
      13 (Nat.land m' (Nat.xor 4095 (row D c)))) acc (Nat.beq q 0)

noncomputable def through (go : Go) (c b : Nat) (bl : List Nat) (r D n q s m' : Nat) (acc : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (put go b bl r D (topOf n c) q s (quads go c b bl r D n q s m' acc)) (quads go c b bl r D n q s m' acc) (Nat.ble r q)

noncomputable def split (go : Go) (p a : Nat) (bl : List Nat) (r D n q s und : Nat) (acc : List St) : List St :=
  skip go p a bl r D n q s
    (bitsLoop (fun c m' acc => through go c (Nat.lor (Nat.lor (bit p) (bit a)) (bit c)) bl r D n q s m' acc) acc
      13 (Nat.land (Nat.land und (Nat.xor 4095 (row D a))) (Nat.pred (bit (Nat.succ n)))))

noncomputable def stage (go : Go) (p : Nat) (bl : List Nat) (r D n q s und old : Nat) (acc : List St) : List St :=
  Bool.rec (motive := fun _ => List St) (split go p (ctz old) bl r D n q s und acc) (last go p bl r D n q s und acc) (Nat.beq old 0)

noncomputable def kids (p : Nat) (f : Nat) : Go :=
  Nat.rec (motive := fun _ => Go) (fun _ _ _ _ _ _ _ => [St.bad])
    (fun _ ih bl r D n q s acc => Bool.rec (motive := fun _ => List St) ((fun und => stage ih p bl r D n q s und (Nat.land und (Nat.pred (bit n))) acc) (Nat.xor 4095 (row D p))) (St.mk bl 0 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff n q 0 :: acc) (Nat.beq r 0)) f

def low (f : Nat) : Nat := Nat.xor f (Nat.land f (Nat.pred f))
def freeOf (b w a : Nat) : Nat :=
  Nat.xor a (Nat.land (Nat.add (Nat.land w (Nat.mul b 0x20010008004002001)) 0x1ffefff7ffbffdffefff) a)

def placed (k : Nat → Nat → Bool) (b w act l : Nat) : Bool :=
  k (Nat.lor w (Nat.shiftRight (Nat.mul b l) 12)) (Nat.lor act (Nat.shiftLeft l 13))

noncomputable def tries (k : Nat → Nat → Bool) (b w act : Nat) (f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih fr => Bool.rec (motive := fun _ => Bool) ((fun l => Bool.rec (motive := fun _ => Bool) (ih (Nat.xor fr l)) true (placed k b w act l)) (low fr)) false (Nat.beq fr 0)) f

noncomputable def place (lim : Nat) (k : Nat → Nat → Bool) (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) k
    (fun b _ ih w act => tries ih b w act 7 (freeOf b w (Nat.land act lim))) l

noncomputable def openOf (nC : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun b _ ih => Bool.rec (motive := fun _ => List Nat) (b :: ih) ih (Nat.beq (Nat.land b nC) 0)) l
noncomputable def closedOf (nC : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun b _ ih => Bool.rec (motive := fun _ => List Nat) ih (b :: ih) (Nat.beq (Nat.land b nC) 0)) l

noncomputable def paint (bl : List Nat) (nC r : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false ((fun g => place (Nat.land (Nat.pred g) 0x20010008004002001000) (place 0x20010008004002001000 (fun _ _ => true) (closedOf nC bl))
      (openOf nC bl) 0 (Nat.lor 4096 g)) (Nat.shiftLeft 4096 (Nat.mul 13 (Nat.sub 6 r)))) (Nat.ble r 3)

def full (D : Nat) : Nat := Nat.land (Nat.add D ONE) 0x800400200100080040020010008004002001000
def gather (t : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul t 0x1001001001001001001001001001001001) 144) 4095
def opens (D : Nat) : Nat := Nat.xor 4095 (gather (full D))

def cnt2 (x : Nat) : Nat :=
  Nat.add (Nat.land x 0x1998ccc6663331998ccc6663331998ccc666333) (Nat.land (Nat.shiftRight x 2) 0x1998ccc6663331998ccc6663331998ccc666333)
def cnt4 (x : Nat) : Nat :=
  Nat.add (Nat.land x 0x7803c01e00f007803c01e00f007803c01e00f) (Nat.add (Nat.land (Nat.shiftRight x 4) 0x7803c01e00f007803c01e00f007803c01e00f) (Nat.land (Nat.shiftRight x 8) 0x7803c01e00f007803c01e00f007803c01e00f))
def counts (D : Nat) : Nat :=
  cnt4 (cnt2 (Nat.add (Nat.land D 0x2aa9554aaa5552aa9554aaa5552aa9554aaa555) (Nat.land (Nat.shiftRight D 1) 0x2aa9554aaa5552aa9554aaa5552aa9554aaa555)))
/-- Find an open point with the most decided pairs; `c` starts with the counts plus 4085 in each field. -/
noncomputable def best (f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 99)
    (fun _ ih c e => (fun h => Bool.rec (motive := fun _ => Nat) (Nat.land (Nat.shiftRight 0x67a83b5924100 (Nat.mul 4 (Nat.mod (low h) 13))) 15) (ih (Nat.add c ONE) e) (Nat.beq h 0)) (Nat.land c e)) f
def openAt (t n : Nat) : Nat :=
  (fun g => Nat.xor g (Nat.land g t)) (Nat.land (Nat.pred (bit (Nat.mul 13 n))) 0x800400200100080040020010008004002001000)
noncomputable def pick (D n : Nat) : Nat := best 12 (Nat.add (counts D) 0x7fabfd5feaff57fabfd5feaff57fabfd5feaff5) (openAt (full D) n)

noncomputable def allSt (g : St → Bool) (l : List St) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => Bool.rec (motive := fun _ => Bool) false ih (g c)) l

noncomputable def descend (g : List St → Bool) (bl : List Nat) (r D n q s p : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (g (kids p 40 bl r D n q s [])) false (Nat.ble n p)

noncomputable def visit (g : St → Bool) (bl : List Nat) (r D n q s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (descend (allSt g) bl r D n q s (pick D n)) true (paint bl (opens D) r)

noncomputable def node (d : Nat) : St → Bool :=
  Nat.rec (motive := fun _ => St → Bool) (fun _ => false)
    (fun _ ih st => St.rec (motive := fun _ => Bool) false (fun bl r D n q s => visit ih bl r D n q s) st) d

/- Stored states: label count (4 bits), quad count (4), slack (8), remaining blocks (4), closed points (12), blocks (12 each). -/
noncomputable def digits (f : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih x => Bool.rec (motive := fun _ => List Nat) (Nat.land x 4095 :: ih (Nat.shiftRight x 12)) [] (Nat.beq x 0)) f
noncomputable def pairsOf (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun b _ ih => Nat.lor (sq b) ih) l
noncomputable def mkD (bl : List Nat) (C : Nat) : Nat :=
  Nat.lor (Nat.lor 0x400100040010004001000400100040010004001 (pairsOf bl)) (Nat.lor (Nat.mul 4095 (sp C)) (Nat.mul C ONE))
noncomputable def sN (x : Nat) : Nat := Nat.land x 15
noncomputable def sQ (x : Nat) : Nat := Nat.land (Nat.shiftRight x 4) 15
noncomputable def sS (x : Nat) : Nat := Nat.land (Nat.shiftRight x 8) 255
noncomputable def sR (x : Nat) : Nat := Nat.land (Nat.shiftRight x 16) 15
noncomputable def sC (x : Nat) : Nat := Nat.land (Nat.shiftRight x 20) 4095
noncomputable def sB (x : Nat) : List Nat := digits 13 (Nat.shiftRight x 32)
noncomputable def stOf (x : Nat) : St := St.mk (sB x) (sR x) (mkD (sB x) (sC x)) (sN x) (sQ x) (sS x)

noncomputable def undec (D : Nat) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => Nat.add (pop (Nat.xor 4095 (row D i))) ih) i
noncomputable def allB (g : Nat → Bool) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => Bool.rec (motive := fun _ => Bool) false ih (g c)) l
noncomputable def anyB (g : Nat → Bool) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c _ ih => Bool.rec (motive := fun _ => Bool) ih true (g c)) l
noncomputable def wf (x : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.ble (undec (mkD (sB x) (sC x)) 12)
          (Nat.add (Nat.mul 6 (Nat.add (sR x) (sQ x))) (Nat.mul 2 (sS x)))) (allB (fun b => Nat.ble (Nat.succ b) (bit (sN x))) (sB x))) (Nat.ble (Nat.succ (sC x)) (bit (sN x)))) (Nat.ble (sN x) 12)

noncomputable def item (T w i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul w i)) (Nat.pred (bit w))
noncomputable def runOne (x : Nat) : Bool := Bool.rec (motive := fun _ => Bool) false (node 13 (stOf x)) (wf x)
noncomputable def run (T w a k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => Bool.rec (motive := fun _ => Bool) false ih (runOne (item T w (Nat.add a i)))) k

/- A relabelling is twelve digits of four bits. -/
noncomputable def img (pi f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih m => Bool.rec (motive := fun _ => Nat) ((fun c => Nat.lor (bit (Nat.land (Nat.shiftRight pi (Nat.mul 4 c)) 15)) (ih (Nat.xor m (bit c)))) (ctz m)) 0 (Nat.beq m 0)) f
noncomputable def fits (bl : List Nat) (r C q x pi : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (allB (fun b' => anyB (fun b => Nat.beq (img pi 13 b) b') bl) (sB x)) (allB (fun b => anyB (Nat.beq (img pi 13 b)) (sB x)) bl)) (Nat.beq (Nat.land (sC x) (img pi 13 C)) (sC x))) (Nat.beq q (sQ x))) (Nat.beq r (sR x))) (Nat.beq (img pi 13 4095) 4095)
noncomputable def follow (T w N : Nat) (l : List St) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun c _ ih E => St.rec (motive := fun _ => Bool) false (fun bl r D _ q _ =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih (Nat.shiftRight E 64)) (fits bl r (gather (full D)) q (item T w (Nat.land (Nat.shiftRight E 48) 65535))
            (Nat.land E 281474976710655))) false (Nat.ble N (Nat.land (Nat.shiftRight E 48) 65535))) (ih E) (paint bl (opens D) r)) c) l
noncomputable def level (T w N x E : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (St.rec (motive := fun _ => Bool) false
    (fun bl r D n q s => descend (fun l => follow T w N l E) bl r D n q s (pick D n)) (stOf x)) (wf x)

noncomputable def allN (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => Bool.rec false ih (p i)) n

theorem allN_spec {p : ℕ → Bool} : ∀ {n : ℕ}, allN p n = true → ∀ i < n, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (Bool.rec false (allN p n) (p n) : Bool) = true := h
    cases hp : p n with
    | false => rw [hp] at h'; exact absurd h' (by simp)
    | true =>
      rw [hp] at h'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact allN_spec h' i h1
      · rw [h1]; exact hp

theorem land_e (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_e (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_e (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_e (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_e (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem mul_e (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem add_e (a b : ℕ) : Nat.add a b = a + b := rfl
theorem sub_e (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem beq_e (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h, h]; exact Nat.beq_refl b
  · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
theorem ble_e (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; exact Nat.ble_eq.mpr h
  · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr (fun h' => h (Nat.ble_eq.mp h'))

theorem tb_bit (i j : ℕ) : (bit i).testBit j = decide (i = j) := by
  show (1 <<< i).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
theorem tb_4095 (j : ℕ) : (4095 : ℕ).testBit j = decide (j < 12) := Nat.testBit_two_pow_sub_one 12 j
theorem tb_8191 (j : ℕ) : (8191 : ℕ).testBit j = decide (j < 13) := Nat.testBit_two_pow_sub_one 13 j
theorem tb_ge {m : ℕ} (hm : m < 4096) {j : ℕ} (hj : 12 ≤ j) : m.testBit j = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) hj))
theorem lt_4096 {m : ℕ} (h : ∀ j, 12 ≤ j → m.testBit j = false) : m < 4096 :=
  Nat.lt_pow_two_of_testBit (n := 12) m h
theorem tb_row (D i j : ℕ) : (row D i).testBit j = (D.testBit (13 * i + j) && decide (j < 12)) := by
  show ((D >>> (13 * i)) &&& 4095).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, tb_4095]
theorem row_lt (D i : ℕ) : row D i < 4096 := Nat.and_lt_two_pow (n := 12) _ (by norm_num)

set_option maxRecDepth 100000 in
private theorem ctz_chk : allN (fun m => Bool.rec (Nat.beq m 0)
    (Nat.beq (Nat.mod m (bit (ctz m))) 0) (Nat.land (Nat.shiftRight m (ctz m)) 1 |>.beq 1)) 4096 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
private theorem ctz_chk2 : allN (fun m => Nat.ble (ctz m) 11) 4096 = true := by decide +kernel
theorem ctz_lt {m : ℕ} (hm : m < 4096) : ctz m < 12 := by
  have h := allN_spec ctz_chk2 m hm
  exact Nat.lt_succ_of_le (Nat.ble_eq.mp h)
theorem ctz_spec {m : ℕ} (hm : m < 4096) (h0 : m ≠ 0) :
    m.testBit (ctz m) = true ∧ ∀ j < ctz m, m.testBit j = false := by
  have h := allN_spec ctz_chk m hm
  cases hb : (Nat.land (Nat.shiftRight m (ctz m)) 1).beq 1 with
  | false => rw [hb] at h; exact absurd (Nat.eq_of_beq_eq_true h) h0
  | true =>
    rw [hb] at h
    have h1 : m % 2 ^ ctz m = 0 := by
      have := Nat.eq_of_beq_eq_true h
      rwa [bit, shl_e, Nat.one_shiftLeft] at this
    have h2 : (m >>> ctz m) &&& 1 = 1 := Nat.eq_of_beq_eq_true hb
    refine ⟨?_, fun j hj => ?_⟩
    · have : ((m >>> ctz m) &&& 1).testBit 0 = true := by rw [h2]; rfl
      rw [Nat.testBit_and, Nat.testBit_shiftRight] at this
      simpa using this
    · have : (m % 2 ^ ctz m).testBit j = false := by rw [h1]; exact Nat.zero_testBit j
      rw [Nat.testBit_mod_two_pow] at this
      simpa [hj] using this

theorem tb_one (m i : ℕ) : (Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1) = m.testBit i := by
  have h : m.testBit i = (((m >>> i) &&& 1).testBit 0) := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight]; simp
  rw [h, beq_e]
  show decide ((m >>> i) &&& 1 = 1) = _
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h1 | h1 <;> simp [Nat.and_one_is_mod, h1]
theorem split64 {b : ℕ} (hb : b < 4096) : b / 64 < 64 ∧ b % 64 < 64 ∧ Nat.add (Nat.mul 64 (b / 64)) (b % 64) = b :=
  ⟨by omega, by omega, Nat.div_add_mod b 64⟩
private theorem sp_chk : allN (fun u => allN (fun v => allN (fun i =>
    Nat.beq (Nat.land (Nat.shiftRight (sp (Nat.add (Nat.mul 64 u) v)) (Nat.mul 13 i)) 8191)
      (Bool.rec 0 1 (Nat.beq (Nat.land (Nat.shiftRight (Nat.add (Nat.mul 64 u) v) i) 1) 1))) 12) 64) 64 = true := by
  decide +kernel
theorem sp_row {b : ℕ} (hb : b < 4096) {i : ℕ} (hi : i < 12) :
    (sp b >>> (13 * i)) &&& 8191 = if b.testBit i then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := split64 hb
  have h := allN_spec (allN_spec (allN_spec sp_chk _ h1) _ h2) i hi
  rw [h3, tb_one] at h
  have h := Nat.eq_of_beq_eq_true h
  cases ht : b.testBit i <;> rw [ht] at h <;> exact h

def fld (k X : ℕ) : ℕ := X / 8192 ^ k % 8192
theorem fld_zero (X : ℕ) : fld 0 X = X % 8192 := by simp [fld]
theorem fld_succ (k X : ℕ) : fld (k + 1) X = fld k (X / 8192) := by
  simp only [fld, pow_succ']; rw [Nat.div_div_eq_div_mul]
theorem fld_lt (k X : ℕ) : fld k X < 8192 := Nat.mod_lt _ (by norm_num)
theorem fld_eq (k X : ℕ) : fld k X = (X >>> (13 * k)) &&& 8191 := by
  rw [show (8191 : ℕ) = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
theorem tb_fld (k X : ℕ) {j : ℕ} (hj : j < 13) : (fld k X).testBit j = X.testBit (13 * k + j) := by
  rw [fld_eq, Nat.testBit_and, Nat.testBit_shiftRight, tb_8191, decide_eq_true hj, Bool.and_true]
theorem fld_add : ∀ (k X Y : ℕ), (∀ i, fld i X + fld i Y < 8192) → fld k (X + Y) = fld k X + fld k Y
  | 0, X, Y, h => by have := h 0; rw [fld_zero, fld_zero] at this; rw [fld_zero, fld_zero, fld_zero]; omega
  | k + 1, X, Y, h => by
    have h0 := h 0
    rw [fld_zero, fld_zero] at h0
    rw [fld_succ, fld_succ, fld_succ, show (X + Y) / 8192 = X / 8192 + Y / 8192 by omega]
    exact fld_add k _ _ (fun i => by have := h (i + 1); rwa [fld_succ, fld_succ] at this)
theorem fld_mul (b : ℕ) : ∀ (k Y : ℕ), (∀ i, b * fld i Y < 8192) → fld k (b * Y) = b * fld k Y
  | 0, Y, h => by have := h 0; rw [fld_zero] at this; rw [fld_zero, fld_zero, Nat.mul_mod, Nat.mod_eq_of_lt]
                  · by_cases hy : Y % 8192 = 0
                    · simp [hy]
                    · have : b < 8192 := lt_of_le_of_lt (Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hy)) this
                      rw [Nat.mod_eq_of_lt this]
                  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) this
  | k + 1, Y, h => by
    have h0 := h 0
    rw [fld_zero] at h0
    have e : b * Y / 8192 = b * (Y / 8192) := by
      conv_lhs => rw [← Nat.div_add_mod Y 8192, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 8192, Nat.mul_assoc]
      rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt h0, Nat.add_zero]
    rw [fld_succ, fld_succ, e]
    exact fld_mul b k _ (fun i => by have := h (i + 1); rwa [fld_succ] at this)
theorem fld_and (k X Y : ℕ) : fld k (X &&& Y) = fld k X &&& fld k Y := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [fld_eq, fld_eq, fld_eq]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases X.testBit (13 * k + j) <;> cases Y.testBit (13 * k + j) <;> cases (8191 : ℕ).testBit j <;> rfl

theorem fld_one (i : ℕ) : fld i ONE ≤ 1 := by
  by_cases h : i < 12
  · interval_cases i <;> decide
  · have : ONE / 8192 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (b := 8192 ^ 12) (by decide)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [fld, this]
theorem fld_sp_le (y i : ℕ) : fld i (sp y) ≤ 1 := by
  show fld i ((_ : ℕ) &&& ONE) ≤ 1
  rw [fld_and]; exact Nat.and_le_right.trans (fld_one i)
theorem tb_mulsp {x y : ℕ} (hx : x < 4096) (hy : y < 4096) {i j : ℕ} (hi : i < 12) (hj : j < 13) :
    (x * sp y).testBit (13 * i + j) = (y.testBit i && x.testBit j) := by
  rw [← tb_fld i _ hj, fld_mul x i (sp y) (fun k => by have := fld_sp_le y k; nlinarith), fld_eq, sp_row hy hi]
  cases y.testBit i <;> simp
theorem tb_sq {b : ℕ} (hb : b < 4096) {i j : ℕ} (hi : i < 12) (hj : j < 13) :
    (sq b).testBit (13 * i + j) = (b.testBit i && b.testBit j) := tb_mulsp hb hb hi hj

set_option maxRecDepth 100000 in
theorem pop_chk : allN (fun m => Nat.beq (pop m) (m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2 +
    m / 64 % 2 + m / 128 % 2 + m / 256 % 2 + m / 512 % 2 + m / 1024 % 2 + m / 2048 % 2)) 4096 = true := by
  decide +kernel

open Finset

abbrev V := Fin 12
def pts (m : ℕ) : Finset V := univ.filter (fun i => m.testBit i.val = true)
theorem mem_pts {m : ℕ} {i : V} : i ∈ pts m ↔ m.testBit i.val = true := by simp [pts]
theorem card_pts (m : ℕ) : (pts m).card = ∑ i ∈ range 12, m / 2 ^ i % 2 := by
  have key : ∀ i : ℕ, (if m.testBit i = true then 1 else 0) = m / 2 ^ i % 2 := fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]; split <;> omega
  rw [pts, card_filter, ← Fin.sum_univ_eq_sum_range (fun i => m / 2 ^ i % 2) 12]
  exact sum_congr rfl fun i _ => key i.val
theorem sum_bits (m : ℕ) : ∑ i ∈ range 12, m / 2 ^ i % 2 = (m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 +
    m / 16 % 2 + m / 32 % 2 + m / 64 % 2 + m / 128 % 2 + m / 256 % 2 + m / 512 % 2 + m / 1024 % 2 + m / 2048 % 2) := by
  simp only [sum_range_succ, sum_range_zero, Nat.reducePow, Nat.div_one, Nat.zero_add]
theorem pop_card {m : ℕ} (hm : m < 4096) : pop m = (pts m).card :=
  (Nat.eq_of_beq_eq_true (allN_spec pop_chk m hm)).trans ((sum_bits m).symm.trans (card_pts m).symm)

structure Sys (S : Finset (Finset V)) : Prop where
  card : ∀ b ∈ S, b.card = 3 ∨ b.card = 4
  lin : ∀ b ∈ S, ∀ b' ∈ S, ∀ i j : V, i ≠ j → i ∈ b → j ∈ b → i ∈ b' → j ∈ b' → b = b'
  quad : (S.filter (fun b => b.card = 4)).card ≤ 1
def Col (S : Finset (Finset V)) : Prop :=
  ∃ c : Finset V → ℕ, (∀ b ∈ S, c b < 6) ∧ ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → c b = c b' → Disjoint b b'
def Dc (D : ℕ) (i j : V) : Prop := D.testBit (13 * i.val + j.val) = true
instance (D : ℕ) (i j : V) : Decidable (Dc D i j) := inferInstanceAs (Decidable (_ = true))
def Uk (S : Finset (Finset V)) (bl : List ℕ) : Finset (Finset V) := S.filter (fun b => b ∉ bl.map pts)
theorem mem_Uk {S : Finset (Finset V)} {bl : List ℕ} {b : Finset V} :
    b ∈ Uk S bl ↔ b ∈ S ∧ ∀ m ∈ bl, pts m ≠ b := by simp [Uk]
def Fr (S : Finset (Finset V)) (bl : List ℕ) (D : ℕ) : Finset (V × V) :=
  univ.filter (fun p => ¬ Dc D p.1 p.2 ∧ ∀ b ∈ Uk S bl, ¬ (p.1 ∈ b ∧ p.2 ∈ b))
theorem mem_Fr {S : Finset (Finset V)} {bl : List ℕ} {D : ℕ} {p : V × V} :
    p ∈ Fr S bl D ↔ ¬ Dc D p.1 p.2 ∧ ∀ b ∈ Uk S bl, ¬ (p.1 ∈ b ∧ p.2 ∈ b) := by simp [Fr]
structure Inv (bl : List ℕ) (D n : ℕ) : Prop where
  le : n ≤ 12
  lt : ∀ m ∈ bl, m < 2 ^ n
  symm : ∀ i j, Dc D i j → Dc D j i
  refl : ∀ i, Dc D i i
  guard : ∀ i : V, D.testBit (13 * i.val + 12) = false
  unif : ∀ σ : Equiv.Perm V, (∀ i : V, i.val < n → σ i = i) → ∀ i j, Dc D i j → Dc D (σ i) (σ j)
structure Cmp (S : Finset (Finset V)) (bl : List ℕ) (r D q s : ℕ) : Prop where
  sub : ∀ m ∈ bl, pts m ∈ S
  cr : (Uk S bl).card = r
  cq : ((Uk S bl).filter (fun b => b.card = 4)).card = q
  un : ∀ b ∈ Uk S bl, ∀ i j, i ∈ b → j ∈ b → i ≠ j → ¬ Dc D i j
  fr : (Fr S bl D).card ≤ 2 * s
def Alive : St → Prop
  | .bad => True
  | .mk bl r D n q s => ∃ S, Sys S ∧ ¬ Col S ∧ Inv bl D n ∧ Cmp S bl r D q s
def Good (l : List St) : Prop := ∃ t ∈ l, Alive t

theorem Good.tail {t : St} {l : List St} (h : Good l) : Good (t :: l) := by
  obtain ⟨u, hu, ha⟩ := h; exact ⟨u, List.mem_cons_of_mem _ hu, ha⟩
theorem Good.head {t : St} {l : List St} (h : Alive t) : Good (t :: l) := ⟨t, List.mem_cons_self, h⟩

def mv (σ : Equiv.Perm V) : Finset V ≃ Finset V := Equiv.finsetCongr σ
theorem mem_mv {σ : Equiv.Perm V} {b : Finset V} {i : V} : i ∈ mv σ b ↔ σ.symm i ∈ b := by
  simp [mv, Finset.mem_map_equiv]
theorem mem_mv' {σ : Equiv.Perm V} {b : Finset V} {i : V} : σ i ∈ mv σ b ↔ i ∈ b := by simp [mem_mv]
theorem card_mv (σ : Equiv.Perm V) (b : Finset V) : (mv σ b).card = b.card := by simp [mv]
def mvS (σ : Equiv.Perm V) (S : Finset (Finset V)) : Finset (Finset V) := S.map (mv σ).toEmbedding
theorem mem_mvS {σ : Equiv.Perm V} {S : Finset (Finset V)} {b : Finset V} : b ∈ mvS σ S ↔ (mv σ).symm b ∈ S := by
  simp [mvS, Finset.mem_map_equiv]
theorem mem_mvS' {σ : Equiv.Perm V} {S : Finset (Finset V)} {b : Finset V} : mv σ b ∈ mvS σ S ↔ b ∈ S := by
  simp [mem_mvS]
theorem exists_mvS {σ : Equiv.Perm V} {S : Finset (Finset V)} {b : Finset V} (h : b ∈ mvS σ S) :
    ∃ a ∈ S, b = mv σ a := ⟨_, mem_mvS.mp h, by simp⟩
theorem sys_mv {σ : Equiv.Perm V} {S : Finset (Finset V)} (h : Sys S) : Sys (mvS σ S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb; obtain ⟨a, ha, rfl⟩ := exists_mvS hb; rw [card_mv]; exact h.card a ha
  · intro b hb b' hb' i j hij h1 h2 h3 h4
    obtain ⟨a, ha, rfl⟩ := exists_mvS hb; obtain ⟨a', ha', rfl⟩ := exists_mvS hb'
    rw [mem_mv] at h1 h2 h3 h4
    rw [h.lin a ha a' ha' _ _ (fun e => hij (σ.symm.injective e)) h1 h2 h3 h4]
  · have : (mvS σ S).filter (fun b => b.card = 4) = mvS σ (S.filter (fun b => b.card = 4)) := by
      ext b; rw [mem_filter, mem_mvS, mem_mvS, mem_filter]
      have := card_mv σ ((mv σ).symm b); rw [Equiv.apply_symm_apply] at this; rw [this]
    rw [this, mvS, card_map]; exact h.quad
theorem col_mv {σ : Equiv.Perm V} {S : Finset (Finset V)} (h : Col (mvS σ S)) : Col S := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun b => c (mv σ b), fun b hb => h1 _ (mem_mvS'.mpr hb), fun b hb b' hb' hne he => ?_⟩
  have := h2 _ (mem_mvS'.mpr hb) _ (mem_mvS'.mpr hb') (fun e => hne ((mv σ).injective e)) he
  rw [Finset.disjoint_left] at this ⊢
  exact fun i hi hi' => this (mem_mv'.mpr hi) (mem_mv'.mpr hi')

theorem exists_perm : ∀ (N : ℕ) (A B : Finset V), (A \ B).card = N → A.card = B.card →
    ∃ σ : Equiv.Perm V, (∀ i, i ∉ A → i ∉ B → σ i = i) ∧ ∀ i, σ i ∈ B ↔ i ∈ A
  | 0, A, B, h, hc => by
    have : A = B := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) hc.ge
    subst this; exact ⟨1, fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  | N + 1, A, B, h, hc => by
    obtain ⟨a, ha⟩ : (A \ B).Nonempty := card_pos.mp (by omega)
    have hBA : (B \ A).card = N + 1 := by rw [← card_sdiff_comm hc, h]
    obtain ⟨b, hb⟩ : (B \ A).Nonempty := card_pos.mp (by omega)
    rw [mem_sdiff] at ha hb
    have hab : a ≠ b := fun e => hb.2 (e ▸ ha.1)
    have hbe : b ∉ A.erase a := fun e => hb.2 (mem_of_mem_erase e)
    obtain ⟨σ, h1, h2⟩ := exists_perm N (insert b (A.erase a)) B
      (by
        have : insert b (A.erase a) \ B = (A \ B).erase a := by
          ext i; simp only [mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | h, h'⟩
            · exact absurd hb.1 h'
            · exact ⟨h.1, h.2, h'⟩
          · rintro ⟨h, h', h''⟩; exact ⟨Or.inr ⟨h, h'⟩, h''⟩
        rw [this, card_erase_of_mem (mem_sdiff.mpr ha), h]; rfl)
      (by rw [card_insert_of_notMem hbe, card_erase_of_mem ha.1, ← hc]
          have := card_pos.mpr ⟨a, ha.1⟩; omega)
    refine ⟨(Equiv.swap a b).trans σ, fun i hi hi' => ?_, fun i => ?_⟩
    · have e1 : i ≠ a := fun e => hi (e ▸ ha.1)
      have e2 : i ≠ b := fun e => hi' (e ▸ hb.1)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne e1 e2]
      exact h1 i (by simp [e2, hi]) hi'
    · rw [Equiv.trans_apply, h2]
      by_cases e1 : i = a
      · subst e1; rw [Equiv.swap_apply_left]; simp [ha.1]
      · by_cases e2 : i = b
        · subst e2; rw [Equiv.swap_apply_right]; simp [hab, hb.2]
        · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; simp [e1, e2]

theorem card_window : ∀ n < 13, ∀ k < 13, n + k ≤ 12 →
    (univ.filter (fun i : V => n ≤ i.val ∧ i.val < n + k)).card = k := by decide +kernel
theorem card_above : ∀ n < 13, (univ.filter (fun i : V => n ≤ i.val)).card = 12 - n := by decide +kernel

theorem pts_mv {σ : Equiv.Perm V} {n m : ℕ} (hσ : ∀ i : V, i.val < n → σ i = i) (hm : m < 2 ^ n) :
    mv σ (pts m) = pts m := by
  have key : ∀ i : V, i ∈ pts m → σ i = i := fun i hi => hσ i (by
    by_contra hc
    rw [mem_pts, Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at hi
    exact absurd hi (by simp))
  ext i; rw [mem_mv]
  constructor
  · intro h; have := key _ h; rw [Equiv.apply_symm_apply] at this; rwa [← this] at h
  · intro h; have := key _ h; rwa [← this, Equiv.symm_apply_apply]

theorem cmp_mv {S : Finset (Finset V)} {bl : List ℕ} {r D n q s : ℕ} {σ : Equiv.Perm V}
    (hσ : ∀ i : V, i.val < n → σ i = i) (hi : Inv bl D n) (h : Cmp S bl r D q s) :
    Uk (mvS σ S) bl = mvS σ (Uk S bl) ∧ Cmp (mvS σ S) bl r D q s := by
  have hU : Uk (mvS σ S) bl = mvS σ (Uk S bl) := by
    ext b; rw [mem_Uk, mem_mvS, mem_mvS, mem_Uk]
    refine and_congr Iff.rfl (forall₂_congr fun m hm => not_congr ?_)
    rw [Equiv.eq_symm_apply, pts_mv hσ (hi.lt m hm)]
  have hσ' : ∀ i : V, i.val < n → σ.symm i = i := fun i hi => by
    rw [Equiv.symm_apply_eq]; exact (hσ i hi).symm
  refine ⟨hU, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro m hm; rw [← pts_mv hσ (hi.lt m hm)]; exact mem_mvS'.mpr (h.sub m hm)
  · rw [hU, mvS, card_map]; exact h.cr
  · have : (mvS σ (Uk S bl)).filter (fun b => b.card = 4) = mvS σ ((Uk S bl).filter (fun b => b.card = 4)) := by
      ext b; rw [mem_filter, mem_mvS, mem_mvS, mem_filter]
      have := card_mv σ ((mv σ).symm b); rw [Equiv.apply_symm_apply] at this; rw [this]
    rw [hU, this, mvS, card_map]; exact h.cq
  · intro b hb i j h1 h2 hij hd
    rw [hU] at hb; obtain ⟨a, ha, rfl⟩ := exists_mvS hb
    rw [mem_mv] at h1 h2
    exact h.un a ha _ _ h1 h2 (fun e => hij (σ.symm.injective e)) (hi.unif σ.symm hσ' i j hd)
  · refine le_trans (le_of_eq ?_) h.fr
    refine card_bij (fun p _ => (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_
    · intro p hp; rw [mem_Fr] at hp ⊢
      refine ⟨fun hd => hp.1 ?_, fun b hb hh => hp.2 (mv σ b) (hU ▸ mem_mvS'.mpr hb) ⟨mem_mv.mpr hh.1, mem_mv.mpr hh.2⟩⟩
      have := hi.unif σ hσ _ _ hd; simpa using this
    · intro p _ p' _ he; simp only [Prod.mk.injEq] at he
      exact Prod.ext (σ.symm.injective he.1) (σ.symm.injective he.2)
    · intro p hp; rw [mem_Fr] at hp
      refine ⟨(σ p.1, σ p.2), ?_, by simp⟩
      rw [mem_Fr]
      refine ⟨fun hd => hp.1 ?_, fun b hb hh => ?_⟩
      · have := hi.unif σ.symm hσ' _ _ hd; simpa using this
      · rw [hU] at hb; obtain ⟨a, ha, rfl⟩ := exists_mvS hb
        exact hp.2 a ha ⟨mem_mv'.mp hh.1, mem_mv'.mp hh.2⟩

theorem norm {S : Finset (Finset V)} {bl : List ℕ} {r D n q s : ℕ} (hS : Sys S) (hc : ¬ Col S)
    (hi : Inv bl D n) (h : Cmp S bl r D q s) {b : Finset V} (hb : b ∈ Uk S bl) :
    ∃ S' b', Sys S' ∧ ¬ Col S' ∧ Cmp S' bl r D q s ∧ b' ∈ Uk S' bl ∧ b'.card = b.card ∧
      (∀ i : V, i.val < n → (i ∈ b' ↔ i ∈ b)) ∧
      (∀ i : V, n ≤ i.val → (i ∈ b' ↔ i.val < n + (b.filter (fun i => n ≤ i.val)).card)) := by
  have hle := hi.le
  set A := b.filter (fun i : V => n ≤ i.val) with hA
  have hAc : A.card ≤ 12 - n := by
    rw [← card_above n (by omega)]; exact card_le_card (filter_subset_filter _ (subset_univ _))
  set B := univ.filter (fun i : V => n ≤ i.val ∧ i.val < n + A.card) with hB
  have hBc : A.card = B.card := (card_window n (by omega) A.card (by omega) (by omega)).symm
  obtain ⟨σ, h1, h2⟩ := exists_perm _ A B rfl hBc
  have hσ : ∀ i : V, i.val < n → σ i = i := fun i hin => h1 i
    (fun hh => by rw [hA, mem_filter] at hh; omega) (fun hh => by rw [hB, mem_filter] at hh; omega)
  have hσ' : ∀ i : V, i.val < n → σ.symm i = i := fun i hi => by
    rw [Equiv.symm_apply_eq]; exact (hσ i hi).symm
  obtain ⟨hU, hC⟩ := cmp_mv hσ hi h
  refine ⟨mvS σ S, mv σ b, sys_mv hS, fun hh => hc (col_mv hh), hC, hU ▸ mem_mvS'.mpr hb, card_mv σ b, ?_, ?_⟩
  · intro i hin; rw [mem_mv, hσ' i hin]
  · intro i hin; rw [mem_mv]
    have h3 := h2 (σ.symm i)
    rw [Equiv.apply_symm_apply, hB, hA, mem_filter, mem_filter] at h3
    have h4 : n ≤ (σ.symm i).val := by
      by_contra hh
      have := hσ _ (not_le.mp hh); rw [Equiv.apply_symm_apply] at this; rw [← this] at hh; exact hh hin
    constructor
    · intro hh; exact (h3.mpr ⟨hh, h4⟩).2.2
    · intro hh; exact (h3.mp ⟨mem_univ _, hin, hh⟩).1

theorem brec {α : Type} (c : Bool) (a b : α) : (Bool.rec (motive := fun _ => α) b a c) = if c = true then a else b := by
  cases c <;> rfl

theorem lt_pow_of {m n : ℕ} (h : ∀ j, n ≤ j → m.testBit j = false) : m < 2 ^ n :=
  Nat.lt_pow_two_of_testBit m h
theorem lt12 {m n : ℕ} (hn : n ≤ 12) (h : m < 2 ^ n) : m < 4096 :=
  h.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
theorem mem_lt {m n : ℕ} (h : m < 2 ^ n) {i : V} (hi : i ∈ pts m) : i.val < n := by
  by_contra hc
  rw [mem_pts, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at hi
  exact absurd hi (by simp)

theorem Dc_sq {D m : ℕ} (hm : m < 4096) {i j : V} : Dc (Nat.lor D (sq m)) i j ↔ Dc D i j ∨ (i ∈ pts m ∧ j ∈ pts m) := by
  unfold Dc
  rw [lor_e, Nat.testBit_or, tb_sq hm i.2 (by omega), mem_pts, mem_pts, Bool.or_eq_true, Bool.and_eq_true]

theorem inv_sq {bl bl' : List ℕ} {D n n' m : ℕ} (h : Inv bl D n) (hn : n ≤ n') (hn' : n' ≤ 12) (hm : m < 2 ^ n')
    (hbl : ∀ k ∈ bl', k ∈ bl ∨ k = m) : Inv bl' (Nat.lor D (sq m)) n' := by
  have hm' := lt12 hn' hm
  refine ⟨hn', ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hbl k hk with h1 | h1
    · exact (h.lt k h1).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
    · rw [h1]; exact hm
  · intro i j; rw [Dc_sq hm', Dc_sq hm']
    rintro (h1 | h1)
    · exact Or.inl (h.symm _ _ h1)
    · exact Or.inr ⟨h1.2, h1.1⟩
  · intro i; exact (Dc_sq hm').mpr (Or.inl (h.refl i))
  · intro i; rw [lor_e, Nat.testBit_or, h.guard i, tb_sq hm' i.2 (by norm_num), tb_ge hm' (le_refl 12)]; simp
  · intro σ hσ i j; rw [Dc_sq hm', Dc_sq hm']
    rintro (h1 | h1)
    · exact Or.inl (h.unif σ (fun i hi => hσ i (hi.trans_le hn)) _ _ h1)
    · rw [hσ i (mem_lt hm h1.1), hσ j (mem_lt hm h1.2)]; exact Or.inr h1

theorem Uk_cons {S : Finset (Finset V)} {bl : List ℕ} {m : ℕ} : Uk S (m :: bl) = (Uk S bl).erase (pts m) := by
  ext b; rw [mem_erase, mem_Uk, mem_Uk]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h2 m List.mem_cons_self e.symm, h1, fun k hk => h2 k (List.mem_cons_of_mem _ hk)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with e | e
    · rw [e]; exact fun e => h1 e.symm
    · exact h3 k e

theorem add_ok {S : Finset (Finset V)} {bl : List ℕ} {r D n q s m n' q' : ℕ} (hS : Sys S) (hc : ¬ Col S)
    (hi : Inv bl D n) (h : Cmp S bl r D q s) (hb : pts m ∈ Uk S bl) (hn : n ≤ n') (hn' : n' ≤ 12)
    (hm : m < 2 ^ n') (hq : q' = if (pts m).card = 4 then 0 else q) :
    Alive (.mk (m :: bl) (Nat.pred r) (Nat.lor D (sq m)) n' q' s) := by
  have hm' := lt12 hn' hm
  refine ⟨S, hS, hc, inv_sq hi hn hn' hm (fun k hk => (List.mem_cons.mp hk).symm), ?_⟩
  have hbS := (mem_Uk.mp hb).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases List.mem_cons.mp hk with e | e
    · rw [e]; exact hbS
    · exact h.sub k e
  · rw [Uk_cons, card_erase_of_mem hb, h.cr]; rfl
  · rw [Uk_cons, filter_erase]
    by_cases h4 : (pts m).card = 4
    · rw [if_pos h4] at hq
      have h5 : pts m ∈ (Uk S bl).filter (fun b => b.card = 4) := mem_filter.mpr ⟨hb, h4⟩
      have h6 : ((Uk S bl).filter (fun b => b.card = 4)).card ≤ 1 :=
        le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) hS.quad
      rw [card_erase_of_mem h5]; omega
    · rw [if_neg h4] at hq
      have h5 : pts m ∉ (Uk S bl).filter (fun b => b.card = 4) := fun h5 => h4 (mem_filter.mp h5).2
      rw [erase_eq_of_notMem h5, h.cq, hq]
  · intro b hb' i j h1 h2 hij hd
    rw [Uk_cons, mem_erase] at hb'
    rcases (Dc_sq hm').mp hd with h3 | h3
    · exact h.un b hb'.2 i j h1 h2 hij h3
    · exact hb'.1 (hS.lin b (mem_Uk.mp hb'.2).1 _ hbS i j hij h1 h2 h3.1 h3.2)
  · refine le_trans (card_le_card ?_) h.fr
    intro p hp; rw [mem_Fr] at hp ⊢
    rw [Dc_sq hm'] at hp
    refine ⟨fun hd => hp.1 (Or.inl hd), fun b hb' hh => ?_⟩
    by_cases e : b = pts m
    · exact hp.1 (Or.inr (e ▸ hh))
    · exact hp.2 b (by rw [Uk_cons]; exact mem_erase.mpr ⟨e, hb'⟩) hh

theorem dec_ok {S : Finset (Finset V)} {bl : List ℕ} {r D q s D' w : ℕ} (h : Cmp S bl r D q s)
    (X : Finset (V × V)) (hX : X ⊆ Fr S bl D) (hc : X.card = 2 * w)
    (hD : ∀ i j, Dc D' i j ↔ Dc D i j ∨ (i, j) ∈ X) : w ≤ s ∧ Cmp S bl r D' q (s - w) := by
  have h1 := card_le_card hX
  have h2 := h.fr
  refine ⟨by omega, h.sub, h.cr, h.cq, ?_, ?_⟩
  · intro b hb i j hib hjb hij hd
    rcases (hD i j).mp hd with h3 | h3
    · exact h.un b hb i j hib hjb hij h3
    · exact (mem_Fr.mp (hX h3)).2 b hb ⟨hib, hjb⟩
  · have h3 : Fr S bl D' ⊆ Fr S bl D \ X := by
      intro p hp; rw [mem_Fr] at hp; rw [mem_sdiff, mem_Fr]
      exact ⟨⟨fun hd => hp.1 ((hD _ _).mpr (Or.inl hd)), hp.2⟩, fun hx => hp.1 ((hD _ _).mpr (Or.inr hx))⟩
    have h4 := card_le_card h3
    rw [card_sdiff_of_subset hX] at h4
    omega

theorem bitsLoop_ok {g : ℕ → ℕ → List St → List St} {acc : List St}
    (hg : ∀ c rest acc', Good acc' → Good (g c rest acc')) :
    ∀ (f m : ℕ), m < 4096 → (Good acc ∨ ∃ c, m.testBit c = true ∧ ∀ rest acc',
      (∀ j, c < j → rest.testBit j = m.testBit j) → rest < 4096 → Good (g c rest acc')) → Good (bitsLoop g acc f m)
  | 0, _, _, _ => ⟨.bad, List.mem_singleton_self _, trivial⟩
  | f + 1, m, hm, h => by
    show Good (Bool.rec (motive := fun _ => List St) (g (ctz m) (Nat.xor m (bit (ctz m))) (bitsLoop g acc f (Nat.xor m (bit (ctz m))))) acc (Nat.beq m 0))
    rw [brec, beq_e]
    by_cases h0 : m = 0
    · rw [if_pos (by simpa using h0)]
      rcases h with h | ⟨c, hc, _⟩
      · exact h
      · rw [h0, Nat.zero_testBit] at hc; exact absurd hc (by simp)
    · rw [if_neg (by simpa using h0)]
      obtain ⟨h1, h2⟩ := ctz_spec hm h0
      have hx : ∀ j, (Nat.xor m (bit (ctz m))).testBit j = (m.testBit j ^^ decide (ctz m = j)) := fun j => by
        rw [xor_e, Nat.testBit_xor, tb_bit]
      have hlt : Nat.xor m (bit (ctz m)) < 4096 := lt_4096 fun j hj => by
        have := ctz_lt hm
        rw [hx, tb_ge hm hj, decide_eq_false (by omega)]; rfl
      rcases h with h | ⟨c, hc, h⟩
      · exact hg _ _ _ (bitsLoop_ok hg f _ hlt (Or.inl h))
      · by_cases e : c = ctz m
        · subst e
          exact h _ _ (fun j hj => by rw [hx, decide_eq_false (by omega)]; simp) hlt
        · refine hg _ _ _ (bitsLoop_ok hg f _ hlt (Or.inr ⟨c, ?_, fun rest acc' hr hl => h rest acc' (fun j hj => ?_) hl⟩))
          · rw [hx, hc, decide_eq_false (fun e' => e e'.symm)]; rfl
          · have : ¬ c < ctz m := fun hh => by rw [h2 c hh] at hc; exact absurd hc (by simp)
            rw [hr j hj, hx, decide_eq_false (by omega)]; simp

theorem bitsLoop_ok' {g : ℕ → ℕ → List St → List St} {acc : List St}
    (hg : ∀ c rest acc', rest < 4096 → Good acc' → Good (g c rest acc')) :
    ∀ (f m : ℕ), m < 4096 → (Good acc ∨ ∃ c, m.testBit c = true ∧ ∀ rest acc',
      (∀ j, c < j → rest.testBit j = m.testBit j) → rest < 4096 → Good (g c rest acc')) → Good (bitsLoop g acc f m)
  | 0, _, _, _ => ⟨.bad, List.mem_singleton_self _, trivial⟩
  | f + 1, m, hm, h => by
    show Good (Bool.rec (motive := fun _ => List St) (g (ctz m) (Nat.xor m (bit (ctz m))) (bitsLoop g acc f (Nat.xor m (bit (ctz m))))) acc (Nat.beq m 0))
    rw [brec, beq_e]
    by_cases h0 : m = 0
    · rw [if_pos (by simpa using h0)]
      rcases h with h | ⟨c, hc, _⟩
      · exact h
      · rw [h0, Nat.zero_testBit] at hc; exact absurd hc (by simp)
    · rw [if_neg (by simpa using h0)]
      obtain ⟨h1, h2⟩ := ctz_spec hm h0
      have hx : ∀ j, (Nat.xor m (bit (ctz m))).testBit j = (m.testBit j ^^ decide (ctz m = j)) := fun j => by
        rw [xor_e, Nat.testBit_xor, tb_bit]
      have hlt : Nat.xor m (bit (ctz m)) < 4096 := lt_4096 fun j hj => by
        have := ctz_lt hm
        rw [hx, tb_ge hm hj, decide_eq_false (by omega)]; rfl
      rcases h with h | ⟨c, hc, h⟩
      · exact hg _ _ _ hlt (bitsLoop_ok' hg f _ hlt (Or.inl h))
      · by_cases e : c = ctz m
        · subst e
          exact h _ _ (fun j hj => by rw [hx, decide_eq_false (by omega)]; simp) hlt
        · refine hg _ _ _ hlt (bitsLoop_ok' hg f _ hlt (Or.inr ⟨c, ?_, fun rest acc' hr hl => h rest acc' (fun j hj => ?_) hl⟩))
          · rw [hx, hc, decide_eq_false (fun e' => e e'.symm)]; rfl
          · have : ¬ c < ctz m := fun hh => by rw [h2 c hh] at hc; exact absurd hc (by simp)
            rw [hr j hj, hx, decide_eq_false (by omega)]; simp

def HG (go : Go) (p : ℕ) : Prop := ∀ bl r D n q s acc, p < n → (Good acc ∨ Alive (.mk bl r D n q s)) → Good (go bl r D n q s acc)

variable {go : Go} {p a b c n r q s D m und : ℕ} {bl : List ℕ} {acc rest : List St}
theorem put_ok (h : HG go p) (hp : p < n) (hh : Good acc ∨ Alive (.mk (b :: bl) (Nat.pred r) (Nat.lor D (sq b)) n q s)) :
    Good (put go b bl r D n q s acc) := h _ _ _ _ _ _ _ hp hh
theorem fresh4_ok (h : HG go p) (hp : p < n) (hh : Good acc ∨ (q ≠ 0 ∧ n + 3 ≤ 12 ∧
    Alive (.mk (Nat.lor (bit p) (Nat.shiftLeft 7 n) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor (bit p) (Nat.shiftLeft 7 n)))) (n + 3) 0 s))) :
    Good (fresh4 go p bl r D n q s acc) := by
  unfold fresh4
  rw [brec, brec, beq_e, ble_e, add_e]
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2
  · rcases hh with hh | hh
    · exact hh
    · exact absurd h1 hh.1
  · exact put_ok h (by omega) (hh.imp id (fun hh => hh.2.2))
  · rcases hh with hh | hh
    · exact hh
    · exact absurd hh.2.1 h2
theorem fresh3_ok (h : HG go p) (hp : p < n) (hh : Good acc ∨ (q < r ∧ n + 2 ≤ 12 ∧
    Alive (.mk (Nat.lor (bit p) (Nat.shiftLeft 3 n) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor (bit p) (Nat.shiftLeft 3 n)))) (n + 2) q s))) :
    Good (fresh3 go p bl r D n q s acc) := by
  unfold fresh3
  rw [brec, brec, ble_e, ble_e, add_e]
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2
  · rcases hh with hh | hh
    · exact hh
    · exact absurd hh.1 (not_lt.mpr h1)
  · exact put_ok h (by omega) (hh.imp id (fun hh => hh.2.2))
  · rcases hh with hh | hh
    · exact hh
    · exact absurd hh.2.1 h2
theorem skip_ok (h : HG go p) (hp : p < n) (hh : Good rest ∨ (s ≠ 0 ∧
    Alive (.mk bl r (Nat.lor D (sq (Nat.lor (bit p) (bit a)))) n q (Nat.pred s)))) :
    Good (skip go p a bl r D n q s rest) := by
  unfold skip
  rw [brec, beq_e]
  simp only [decide_eq_true_eq]
  split_ifs with h1
  · rcases hh with hh | hh
    · exact hh
    · exact absurd h1 hh.1
  · exact h _ _ _ _ _ _ _ hp (hh.imp id (fun hh => hh.2))

theorem mem_pts2 {p a : ℕ} {i : V} : i ∈ pts (Nat.lor (bit p) (bit a)) ↔ p = i.val ∨ a = i.val := by
  rw [mem_pts, lor_e, Nat.testBit_or, tb_bit, tb_bit]; simp
theorem mem_pts3 {p a c : ℕ} {i : V} : i ∈ pts (Nat.lor (Nat.lor (bit p) (bit a)) (bit c)) ↔ p = i.val ∨ a = i.val ∨ c = i.val := by
  rw [mem_pts, lor_e, lor_e, Nat.testBit_or, Nat.testBit_or, tb_bit, tb_bit, tb_bit]; simp [or_assoc]
theorem mem_pts4 {p a c e : ℕ} {i : V} : i ∈ pts (Nat.lor (Nat.lor (Nat.lor (bit p) (bit a)) (bit c)) (bit e)) ↔
    p = i.val ∨ a = i.val ∨ c = i.val ∨ e = i.val := by
  rw [mem_pts, lor_e, lor_e, lor_e, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, tb_bit, tb_bit, tb_bit, tb_bit]; simp [or_assoc]
theorem bit_lt {i n : ℕ} (h : i < n) : bit i < 2 ^ n := by
  show 1 <<< i < _; rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) h
theorem lor_lt {x y n : ℕ} (h : x < 2 ^ n) (h' : y < 2 ^ n) : Nat.lor x y < 2 ^ n := Nat.or_lt_two_pow h h'
theorem topOf_e : topOf n c = if c = n then n + 1 else n := by
  unfold topOf; rw [brec, beq_e]; simp only [decide_eq_true_eq]
theorem topOf_ge : n ≤ topOf n c := by rw [topOf_e]; split_ifs <;> omega

theorem quads_ok (h : HG go p) (hp : p < n) (hm : m < 4096) (hh : Good acc ∨ (q ≠ 0 ∧
    ((∃ e, m.testBit e = true ∧ (row D c).testBit e = false ∧
      Alive (.mk (Nat.lor b (bit e) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor b (bit e)))) (topOf n e) 0 s)) ∨
    (c = n ∧ n + 2 ≤ 12 ∧
      Alive (.mk (Nat.lor b (bit (n + 1)) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor b (bit (n + 1))))) (n + 2) 0 s))))) :
    Good (quads go c b bl r D n q s m acc) := by
  unfold quads
  rw [brec, brec, brec, beq_e, beq_e, ble_e, add_e]
  simp only [decide_eq_true_eq]
  split_ifs with h1 h2 h3
  · rcases hh with hh | hh
    · exact hh
    · exact absurd h1 hh.1
  all_goals
    refine bitsLoop_ok (fun e rest acc' ha => put_ok h (hp.trans_le topOf_ge) (Or.inl ha)) _ _
      (lt_of_le_of_lt Nat.and_le_left hm) ?_
    rcases hh with hh | ⟨_, ⟨e, h4, h5, h6⟩ | ⟨h4, h5, h6⟩⟩
  · exact Or.inl (put_ok h (by omega) (Or.inl hh))
  · refine Or.inr ⟨e, ?_, fun rest acc' _ _ => put_ok h (hp.trans_le topOf_ge) (Or.inr h6)⟩
    rw [land_e, xor_e, Nat.testBit_and, Nat.testBit_xor, h4, h5, tb_4095]
    have : e < 12 := by by_contra hc; rw [tb_ge hm (not_lt.mp hc)] at h4; exact absurd h4 (by simp)
    simp [this]
  · exact Or.inl (put_ok h (by omega) (Or.inr h6))
  · exact Or.inl hh
  · refine Or.inr ⟨e, ?_, fun rest acc' _ _ => put_ok h (hp.trans_le topOf_ge) (Or.inr h6)⟩
    rw [land_e, xor_e, Nat.testBit_and, Nat.testBit_xor, h4, h5, tb_4095]
    have : e < 12 := by by_contra hc; rw [tb_ge hm (not_lt.mp hc)] at h4; exact absurd h4 (by simp)
    simp [this]
  · exact absurd h5 h3
  · exact Or.inl hh
  · refine Or.inr ⟨e, ?_, fun rest acc' _ _ => put_ok h (hp.trans_le topOf_ge) (Or.inr h6)⟩
    rw [land_e, xor_e, Nat.testBit_and, Nat.testBit_xor, h4, h5, tb_4095]
    have : e < 12 := by by_contra hc; rw [tb_ge hm (not_lt.mp hc)] at h4; exact absurd h4 (by simp)
    simp [this]
  · exact absurd h4 h2

theorem through_ok (h : HG go p) (hp : p < n) (hm : m < 4096) (hh : Good acc ∨
    (q < r ∧ Alive (.mk (b :: bl) (Nat.pred r) (Nat.lor D (sq b)) (topOf n c) q s)) ∨ (q ≠ 0 ∧
    ((∃ e, m.testBit e = true ∧ (row D c).testBit e = false ∧
      Alive (.mk (Nat.lor b (bit e) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor b (bit e)))) (topOf n e) 0 s)) ∨
    (c = n ∧ n + 2 ≤ 12 ∧
      Alive (.mk (Nat.lor b (bit (n + 1)) :: bl) (Nat.pred r) (Nat.lor D (sq (Nat.lor b (bit (n + 1))))) (n + 2) 0 s))))) :
    Good (through go c b bl r D n q s m acc) := by
  unfold through
  rw [brec, ble_e]; simp only [decide_eq_true_eq]
  split_ifs with h1
  · refine quads_ok h hp hm ?_
    rcases hh with hh | hh | hh
    · exact Or.inl hh
    · exact absurd hh.1 (not_lt.mpr h1)
    · exact Or.inr hh
  · refine put_ok h (hp.trans_le topOf_ge) ?_
    rcases hh with hh | hh | hh
    · exact Or.inl (quads_ok h hp hm (Or.inl hh))
    · exact Or.inr hh.2
    · exact Or.inl (quads_ok h hp hm (Or.inr hh))

theorem tb_und {D p j : ℕ} (hj : j < 12) : (Nat.xor 4095 (row D p)).testBit j = !(D.testBit (13 * p + j)) := by
  rw [xor_e, Nat.testBit_xor, tb_4095, tb_row, decide_eq_true hj, Bool.and_true, Bool.true_xor]
theorem und_lt (D p : ℕ) : Nat.xor 4095 (row D p) < 4096 := Nat.xor_lt_two_pow (n := 12) (by norm_num) (row_lt D p)
theorem mem_und {D : ℕ} {p i : V} : i ∈ pts (Nat.xor 4095 (row D p.val)) ↔ ¬ Dc D p i := by
  rw [mem_pts, tb_und i.2, Dc]; simp

theorem q_ne {S : Finset (Finset V)} {bl : List ℕ} {r D q s : ℕ} (h : Cmp S bl r D q s) {b : Finset V} (hb : b ∈ Uk S bl)
    (h4 : b.card = 4) : q ≠ 0 := by
  rw [← h.cq]; exact (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, h4⟩⟩).ne'
theorem q_lt {S : Finset (Finset V)} {bl : List ℕ} {r D q s : ℕ} (h : Cmp S bl r D q s) {b : Finset V} (hb : b ∈ Uk S bl)
    (h4 : b.card ≠ 4) : q < r := by
  rw [← h.cq, ← h.cr]
  exact card_lt_card ⟨filter_subset _ _, fun hh => h4 (mem_filter.mp (hh hb)).2⟩

theorem mem_run {p n k c : ℕ} (hk : ∀ j, k.testBit j = decide (j < c)) {i : V} :
    i ∈ pts (Nat.lor (bit p) (Nat.shiftLeft k n)) ↔ p = i.val ∨ (n ≤ i.val ∧ i.val < n + c) := by
  rw [mem_pts, lor_e, shl_e, Nat.testBit_or, tb_bit, Nat.testBit_shiftLeft, hk]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega
theorem run_lt {k n c : ℕ} (hk : k < 2 ^ c) : Nat.shiftLeft k n < 2 ^ (n + c) := by
  rw [shl_e, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hk (by positivity)

theorem Dc_close {D : ℕ} {p i j : V} : Dc (Nat.lor D (Nat.lor (Nat.mul (Nat.xor 4095 (row D p.val)) (sp (bit p.val)))
    (Nat.mul (bit p.val) (sp (Nat.xor 4095 (row D p.val)))))) i j ↔
      Dc D i j ∨ (i = p ∧ ¬ Dc D p j) ∨ (j = p ∧ ¬ Dc D p i) := by
  have h1 : bit p.val < 4096 := bit_lt (n := 12) p.2
  have h2 := und_lt D p.val
  rw [← mem_und, ← mem_und, mem_pts, mem_pts]
  unfold Dc
  rw [lor_e, lor_e, mul_e, mul_e, Nat.testBit_or, Nat.testBit_or, tb_mulsp h2 h1 i.2 (by omega), tb_mulsp h1 h2 i.2 (by omega),
    tb_bit, tb_bit]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  constructor
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inr ⟨h'.symm, h⟩)
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inr ⟨h', h.symm⟩)

theorem inv_close {bl : List ℕ} {D n : ℕ} {p : V} (h : Inv bl D n) (hp : p.val < n) :
    Inv bl (Nat.lor D (Nat.lor (Nat.mul (Nat.xor 4095 (row D p.val)) (sp (bit p.val)))
    (Nat.mul (bit p.val) (sp (Nat.xor 4095 (row D p.val)))))) n := by
  have h1 : bit p.val < 4096 := bit_lt (n := 12) p.2
  have h2 := und_lt D p.val
  refine ⟨h.le, h.lt, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [Dc_close, Dc_close]
    rintro (h | h | h)
    · exact Or.inl (by assumption |> ‹Inv bl D n›.symm _ _)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro i; exact Dc_close.mpr (Or.inl (h.refl i))
  · intro i
    rw [lor_e, lor_e, mul_e, mul_e, Nat.testBit_or, Nat.testBit_or, h.guard i, tb_mulsp h2 h1 i.2 (by norm_num),
      tb_mulsp h1 h2 i.2 (by norm_num), tb_ge h1 (le_refl 12), tb_ge h2 (le_refl 12)]; simp
  · intro σ hσ i j; rw [Dc_close, Dc_close]
    have hs := hσ p hp
    rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (h.unif σ hσ _ _ h1)
    · by_cases h3 : Dc D (σ i) (σ j)
      · exact Or.inl h3
      · rw [h1, hs] at h3 ⊢; exact Or.inr (Or.inl ⟨rfl, h3⟩)
    · by_cases h3 : Dc D (σ i) (σ j)
      · exact Or.inl h3
      · rw [h1, hs] at h3 ⊢; exact Or.inr (Or.inr ⟨rfl, fun h4 => h3 (h.symm _ _ h4)⟩)

variable {go : Go} {n r q s D : ℕ} {bl : List ℕ} {acc rest : List St} {p a : V}

theorem last_ok (h : HG go p.val) (hp : p.val < n) (hh : Good acc ∨ Alive (.mk bl r D n q s))
    (hold : ∀ j : V, j.val < n → Dc D p j) :
    Good (last go p.val bl r D n q s (Nat.xor 4095 (row D p.val)) acc) := by
  unfold last
  rw [brec, beq_e]; simp only [decide_eq_true_eq]
  split_ifs with h0
  · rcases hh with hh | hh
    · exact hh.tail
    · exact Good.head hh
  unfold close
  rw [brec, ble_e]; simp only [decide_eq_true_eq]
  suffices hs : Good (fresh3 go p.val bl r D n q s (fresh4 go p.val bl r D n q s acc)) ∨
      (pop (Nat.xor 4095 (row D p.val)) ≤ s ∧ Alive (.mk bl r (Nat.lor D (Nat.lor (Nat.mul (Nat.xor 4095 (row D p.val)) (sp (bit p.val)))
        (Nat.mul (bit p.val) (sp (Nat.xor 4095 (row D p.val)))))) n q (s - pop (Nat.xor 4095 (row D p.val))))) by
    rcases hs with hs | hs
    · split_ifs
      · exact hs.tail
      · exact hs
    · rw [if_pos hs.1]; exact Good.head hs.2
  rcases hh with hh | ⟨S, hS, hc, hi, hC⟩
  · exact Or.inl (fresh3_ok h hp (Or.inl (fresh4_ok h hp (Or.inl hh))))
  by_cases hb : ∃ b ∈ Uk S bl, p ∈ b
  · left
    obtain ⟨b, hb, hpb⟩ := hb
    obtain ⟨S', b', hS', hc', hC', hb', hcard, h1, h2⟩ := norm hS hc hi hC hb
    have hfil : b.filter (fun i : V => n ≤ i.val) = b.erase p := by
      ext i; rw [mem_filter, mem_erase]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨fun e => by rw [e] at h4; omega, h3⟩
      · rintro ⟨h3, h4⟩
        refine ⟨h4, ?_⟩
        by_contra h5
        exact hC.un b hb p i hpb h4 h3.symm (hold i (not_le.mp h5))
    have hk : (b.erase p).card = b.card - 1 := card_erase_of_mem hpb
    have hle : (b.erase p).card ≤ 12 - n := by
      rw [← hfil, ← card_above n (by have := hi.le; omega)]; exact card_le_card (filter_subset_filter _ (subset_univ _))
    rw [hfil, hk] at h2
    rw [hk] at hle
    have hmem : ∀ i : V, i ∈ b' ↔ p.val = i.val ∨ (n ≤ i.val ∧ i.val < n + (b.card - 1)) := by
      intro i
      by_cases h3 : i.val < n
      · rw [h1 i h3]
        constructor
        · intro h4; left
          by_contra h5
          exact hC.un b hb p i hpb h4 (fun e => h5 (congrArg _ e)) (hold i h3)
        · rintro (h4 | h4)
          · rwa [← Fin.ext h4]
          · omega
      · rw [h2 i (not_lt.mp h3)]; omega
    have hle' := hi.le
    rcases hS.card b (mem_Uk.mp hb).1 with h3 | h3
    · have e : b' = pts (Nat.lor (bit p.val) (Nat.shiftLeft 3 n)) := by
        ext i; rw [hmem, mem_run (c := 2) (fun j => Nat.testBit_two_pow_sub_one 2 j), h3]
      rw [h3] at hle hcard
      refine fresh3_ok h hp (Or.inr ⟨q_lt hC hb (by omega), by omega, ?_⟩)
      refine add_ok hS' hc' hi hC' (e ▸ hb') (by omega) (by omega)
        (lor_lt (bit_lt (by omega)) (run_lt (by norm_num))) ?_
      rw [← e, if_neg (by omega)]
    · have e : b' = pts (Nat.lor (bit p.val) (Nat.shiftLeft 7 n)) := by
        ext i; rw [hmem, mem_run (c := 3) (fun j => Nat.testBit_two_pow_sub_one 3 j), h3]
      rw [h3] at hle hcard
      refine fresh3_ok h hp (Or.inl (fresh4_ok h hp (Or.inr ⟨q_ne hC hb h3, by omega, ?_⟩)))
      refine add_ok hS' hc' hi hC' (e ▸ hb') (by omega) (by omega)
        (lor_lt (bit_lt (by omega)) (run_lt (by norm_num))) ?_
      rw [← e, if_pos (by omega)]
  · right
    have hpp : p ∉ pts (Nat.xor 4095 (row D p.val)) := fun hh => mem_und.mp hh (hi.refl p)
    set U := pts (Nat.xor 4095 (row D p.val)) with hU
    have key : ∀ i j, (i, j) ∈ U.image (fun j => (p, j)) ∪ U.image (fun j => (j, p)) ↔ (i = p ∧ ¬ Dc D p j) ∨ (j = p ∧ ¬ Dc D p i) := by
      intro i j
      simp only [mem_union, mem_image, Prod.mk.injEq, hU, mem_und]
      constructor
      · rintro (⟨x, h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩)
        · exact Or.inl ⟨h2.symm, h3 ▸ h1⟩
        · exact Or.inr ⟨h3.symm, h2 ▸ h1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨j, h2, h1.symm, rfl⟩
        · exact Or.inr ⟨i, h2, rfl, h1.symm⟩
    obtain ⟨h1, h2⟩ := dec_ok (w := pop (Nat.xor 4095 (row D p.val))) (D' := Nat.lor D (Nat.lor (Nat.mul (Nat.xor 4095 (row D p.val)) (sp (bit p.val)))
        (Nat.mul (bit p.val) (sp (Nat.xor 4095 (row D p.val)))))) hC (U.image (fun j => (p, j)) ∪ U.image (fun j => (j, p)))
      (by
        rintro ⟨i, j⟩ hx
        rw [key] at hx; rw [mem_Fr]
        refine ⟨?_, fun b hb' hh => ?_⟩
        · rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
          · exact hx
          · exact fun hd => hx (hi.symm _ _ hd)
        · rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hb ⟨b, hb', hh.1⟩
          · exact hb ⟨b, hb', hh.2⟩)
      (by
        rw [card_union_of_disjoint, card_image_of_injective _ (fun x y e => (Prod.mk.inj e).2),
          card_image_of_injective _ (fun x y e => (Prod.mk.inj e).1), pop_card (und_lt D p.val)]
        · show _ = 2 * U.card; omega
        · rw [Finset.disjoint_left]
          intro x h1 h2
          obtain ⟨j, h3, rfl⟩ := mem_image.mp h1
          obtain ⟨j', h4, h5⟩ := mem_image.mp h2
          exact hpp ((Prod.mk.inj h5).1 ▸ h4))
      (fun i j => by rw [Dc_close, key])
    exact ⟨h1, S, hS, hc, inv_close hi hp, h2⟩

theorem split_ok (h : HG go p.val) (hp : p.val < n) (ha : a.val < n) (hd : ¬ Dc D p a) (hh : Good acc ∨ Alive (.mk bl r D n q s)) :
    Good (split go p.val a.val bl r D n q s (Nat.xor 4095 (row D p.val)) acc) := by
  unfold split
  set M := Nat.land (Nat.land (Nat.xor 4095 (row D p.val)) (Nat.xor 4095 (row D a.val))) (Nat.pred (bit (Nat.succ n))) with hM
  have hMl : M < 4096 := lt_of_le_of_lt (Nat.and_le_left.trans Nat.and_le_left) (und_lt D p.val)
  have tbM : ∀ j : V, M.testBit j.val = true ↔ ¬ Dc D p j ∧ ¬ Dc D a j ∧ j.val ≤ n := by
    intro j
    have e : Nat.pred (bit (Nat.succ n)) = 2 ^ (n + 1) - 1 := by
      show (1 <<< (n + 1)) - 1 = _; rw [Nat.one_shiftLeft]
    rw [hM, land_e, land_e, Nat.testBit_and, Nat.testBit_and, tb_und j.2, tb_und j.2, e, Nat.testBit_two_pow_sub_one]
    simp [Dc, and_assoc]
  have hmono' : ∀ c m' acc', m' < 4096 → Good acc' → Good (through go c (Nat.lor (Nat.lor (bit p.val) (bit a.val)) (bit c)) bl r D n q s
      m' acc') := fun c m' acc' hm ha => through_ok h hp hm (Or.inl ha)
  rcases hh with hh | ⟨S, hS, hc, hi, hC⟩
  · exact skip_ok h hp (Or.inl (bitsLoop_ok' hmono' _ _ hMl (Or.inl hh)))
  have hle' := hi.le
  have hpa : p ≠ a := fun e => hd (e ▸ hi.refl p)
  by_cases hb : ∃ b ∈ Uk S bl, p ∈ b ∧ a ∈ b
  · refine skip_ok h hp (Or.inl (bitsLoop_ok' hmono' _ _ hMl (Or.inr ?_)))
    obtain ⟨b, hb, hpb, hab⟩ := hb
    obtain ⟨S', b', hS', hc', hC', hb', hcard, h1, h2⟩ := norm hS hc hi hC hb
    have hpb' := (h1 p hp).mpr hpb
    have hab' := (h1 a ha).mpr hab
    have hun := hC'.un b' hb'
    have hrem : ((b'.erase p).erase a).card = b'.card - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hpa.symm, hab'⟩), card_erase_of_mem hpb']; omega
    have hmem : ∀ i, i ∈ b' ↔ i = p ∨ i = a ∨ i ∈ (b'.erase p).erase a := by
      intro i; rw [mem_erase, mem_erase]
      constructor
      · intro h3; by_cases e : i = p
        · exact Or.inl e
        · by_cases e' : i = a
          · exact Or.inr (Or.inl e')
          · exact Or.inr (Or.inr ⟨e', e, h3⟩)
      · rintro (rfl | rfl | h3)
        · exact hpb'
        · exact hab'
        · exact h3.2.2
    have fresh : ∀ i ∈ b', n ≤ i.val → ∀ j : V, n ≤ j.val → j.val ≤ i.val → j ∈ b' := fun i hi' hn j hj hji =>
      (h2 j hj).mpr (lt_of_le_of_lt hji ((h2 i hn).mp hi'))
    have bitM : ∀ c ∈ b', c ≠ p → c ≠ a → c.val ≤ n → M.testBit c.val = true := fun c hc' h3 h4 h5 =>
      (tbM c).mpr ⟨hun p c hpb' hc' h3.symm, hun a c hab' hc' h4.symm, h5⟩
    have bt : ∀ {c : V}, c.val ≤ n → bit c.val < 2 ^ (topOf n c.val) := fun {c} hcn => bit_lt (by rw [topOf_e]; split_ifs <;> omega)
    have bt' : ∀ {i c : ℕ}, i < n → bit i < 2 ^ (topOf n c) := fun {i c} hin => bit_lt (hin.trans_le topOf_ge)
    have tl : ∀ {c : V}, topOf n c.val ≤ 12 := fun {c} => by have := c.2; rw [topOf_e]; split_ifs <;> omega
    rcases hS'.card b' (mem_Uk.mp hb').1 with h3 | h3
    · rw [h3] at hrem
      obtain ⟨c, hcc⟩ := card_eq_one.mp hrem
      rw [hcc] at hmem
      simp only [mem_singleton] at hmem
      have hcb : c ∈ b' := (hmem c).mpr (Or.inr (Or.inr rfl))
      have hc3 : c ≠ a ∧ c ≠ p := by
        have : c ∈ (b'.erase p).erase a := hcc ▸ mem_singleton_self c
        rw [mem_erase, mem_erase] at this; exact ⟨this.1, this.2.1⟩
      have hcn : c.val ≤ n := by
        by_contra h4
        have hn12 : n < 12 := by have := c.2; omega
        have h5 := fresh c hcb (by omega) ⟨n, hn12⟩ (le_refl n) (by simpa using (not_le.mp h4).le)
        rcases (hmem _).mp h5 with e | e | e
        · rw [← e] at hp; simp at hp
        · rw [← e] at ha; simp at ha
        · rw [← e] at h4; simp at h4
      refine ⟨c.val, bitM c hcb hc3.2 hc3.1 hcn, fun rest acc' hr hl => through_ok h hp hl (Or.inr (Or.inl ⟨q_lt hC' hb' (by omega), ?_⟩))⟩
      have e : b' = pts (Nat.lor (Nat.lor (bit p.val) (bit a.val)) (bit c.val)) := by
        ext i; rw [hmem, mem_pts3]; simp only [Fin.ext_iff, eq_comm]
      refine add_ok hS' hc' hi hC' (e ▸ hb') topOf_ge tl (lor_lt (lor_lt (bt' hp) (bt' ha)) (bt hcn)) ?_
      rw [← e, if_neg (by omega)]
    · rw [h3] at hrem
      have hq0 := q_ne hC' hb' h3
      obtain ⟨c, e, hce, hcc⟩ : ∃ c e : V, c.val < e.val ∧ (b'.erase p).erase a = {c, e} := by
        obtain ⟨x, y, hxy, hx⟩ := card_eq_two.mp hrem
        rcases lt_or_gt_of_ne (fun e => hxy (Fin.ext e)) with h4 | h4
        · exact ⟨x, y, h4, hx⟩
        · exact ⟨y, x, h4, by rw [hx, pair_comm]⟩
      have hc3 : c ∈ (b'.erase p).erase a := by rw [hcc]; simp
      have he3 : e ∈ (b'.erase p).erase a := by rw [hcc]; simp
      rw [hcc] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rw [mem_erase, mem_erase] at hc3 he3
      have hcn : c.val ≤ n := by
        by_contra h4
        have hn12 : n < 12 := by have := c.2; omega
        have h5 := fresh c hc3.2.2 (by omega) ⟨n, hn12⟩ (le_refl n) (by simpa using (not_le.mp h4).le)
        rcases (hmem _).mp h5 with e' | e' | e' | e'
        · rw [← e'] at hp; simp at hp
        · rw [← e'] at ha; simp at ha
        · rw [← e'] at h4; simp at h4
        · rw [← e'] at hce; simp at hce; omega
      have eb : b' = pts (Nat.lor (Nat.lor (Nat.lor (bit p.val) (bit a.val)) (bit c.val)) (bit e.val)) := by
        ext i; rw [hmem, mem_pts4]; simp only [Fin.ext_iff, eq_comm]
      refine ⟨c.val, bitM c hc3.2.2 hc3.2.1 hc3.1 hcn, fun rest acc' hr hl => through_ok h hp hl (Or.inr (Or.inr ⟨hq0, ?_⟩))⟩
      by_cases hen : e.val ≤ n
      · left
        refine ⟨e.val, by rw [hr _ hce]; exact bitM e he3.2.2 he3.2.1 he3.1 hen, ?_, ?_⟩
        · have := hun c e hc3.2.2 he3.2.2 (fun h4 => by rw [h4] at hce; omega)
          rw [tb_row]; unfold Dc at this; simp [this]
        · refine add_ok hS' hc' hi hC' (eb ▸ hb') topOf_ge tl
            (lor_lt (lor_lt (lor_lt (bt' hp) (bt' ha)) (bit_lt (hce.trans_le hen |>.trans_le topOf_ge))) (bt hen)) ?_
          rw [← eb, if_pos h3]
      · right
        have hn12 : n + 1 < 12 := by have := e.2; omega
        have h5 := fresh e he3.2.2 (by omega) ⟨n, by omega⟩ (le_refl n) (by simpa using (not_le.mp hen).le)
        have h6 := fresh e he3.2.2 (by omega) ⟨n + 1, hn12⟩ (by simp) (by simpa using not_le.mp hen)
        have ec : c.val = n := by
          rcases (hmem _).mp h5 with e' | e' | e' | e'
          · rw [← e'] at hp; simp at hp
          · rw [← e'] at ha; simp at ha
          · rw [← e']
          · rw [← e'] at hen; simp at hen
        have ee : e.val = n + 1 := by
          rcases (hmem _).mp h6 with e' | e' | e' | e'
          · rw [← e'] at hp; simp at hp
          · rw [← e'] at ha; simp at ha
          · rw [← e'] at hcn; simp at hcn
          · rw [← e']
        refine ⟨ec, by omega, ?_⟩
        rw [← ee]
        refine add_ok hS' hc' hi hC' (eb ▸ hb') (by omega) (by omega)
            (lor_lt (lor_lt (lor_lt (bit_lt (by omega)) (bit_lt (by omega))) (bit_lt (by omega))) (bit_lt (by omega))) ?_
        rw [← eb, if_pos h3]
  · refine skip_ok h hp (Or.inr ?_)
    have hm : Nat.lor (bit p.val) (bit a.val) < 2 ^ n := lor_lt (bit_lt hp) (bit_lt ha)
    have hXmem : ∀ i j : V, (i, j) ∈ ({(p, a), (a, p)} : Finset (V × V)) ↔ (i = p ∧ j = a) ∨ (i = a ∧ j = p) := by
      intro i j; simp
    obtain ⟨h1, h2⟩ := dec_ok (w := 1) (D' := Nat.lor D (sq (Nat.lor (bit p.val) (bit a.val)))) hC {(p, a), (a, p)}
      (by
        rintro ⟨i, j⟩ hx
        rw [hXmem] at hx; rw [mem_Fr]
        refine ⟨?_, fun b hb' hh => ?_⟩
        · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hd
          · exact fun h3 => hd (hi.symm _ _ h3)
        · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb ⟨b, hb', hh.1, hh.2⟩
          · exact hb ⟨b, hb', hh.2, hh.1⟩)
      (by rw [card_pair (fun e => hpa (Prod.mk.inj e).1)])
      (fun i j => by
        rw [Dc_sq (lt12 hle' hm), hXmem, mem_pts2, mem_pts2]
        constructor
        · rintro (h3 | ⟨h3, h4⟩)
          · exact Or.inl h3
          · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
            · exact Or.inl (by rw [← Fin.ext h3, ← Fin.ext h4]; exact hi.refl p)
            · exact Or.inr (Or.inl ⟨(Fin.ext h3).symm, (Fin.ext h4).symm⟩)
            · exact Or.inr (Or.inr ⟨(Fin.ext h3).symm, (Fin.ext h4).symm⟩)
            · exact Or.inl (by rw [← Fin.ext h3, ← Fin.ext h4]; exact hi.refl a)
        · rintro (h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h3
          · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
    exact ⟨by omega, S, hS, hc, inv_sq hi le_rfl hle' hm (fun k hk => Or.inl hk), h2⟩

theorem tb12 {x : ℕ} (hx : x < 8192) : x.testBit 12 = decide (4096 ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; congr 1; apply propext; constructor <;> intro h <;> omega

theorem low_spec : ∀ f : ℕ, f ≠ 0 → ∃ c, low f = 2 ^ c ∧ f.testBit c = true := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro h0
    rcases Nat.even_or_odd' f with ⟨g, hg | hg⟩
    · obtain ⟨c, h1, h2⟩ := ih g (by omega) (by omega)
      refine ⟨c + 1, ?_, ?_⟩
      · rw [pow_succ', ← h1]
        show f ^^^ (f &&& (f - 1)) = 2 * (g ^^^ (g &&& (g - 1)))
        apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero => simp [hg, Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_xor, Nat.testBit_and]
          simp only [Nat.testBit_succ]
          rw [show f / 2 = g by omega, show (f - 1) / 2 = g - 1 by omega, Nat.mul_div_cancel_left _ (by norm_num),
            Nat.testBit_xor, Nat.testBit_and]
      · rw [Nat.testBit_succ, show f / 2 = g by omega]; exact h2
    · refine ⟨0, ?_, ?_⟩
      · show f ^^^ (f &&& (f - 1)) = 2 ^ 0
        apply Nat.eq_of_testBit_eq; intro j
        cases j with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_and]
          simp only [Nat.testBit_zero]
          rw [show f % 2 = 1 by omega, show (f - 1) % 2 = 0 by omega]; rfl
        | succ j =>
          rw [Nat.testBit_xor, Nat.testBit_and]
          simp only [Nat.testBit_succ]
          rw [show f / 2 = g by omega, show (f - 1) / 2 = g by omega]; simp
      · rw [Nat.testBit_zero, hg]; simp

theorem tries_ok {k : ℕ → ℕ → Bool} {b w act : ℕ} : ∀ (f fr : ℕ), tries k b w act f fr = true →
    ∃ c, fr.testBit c = true ∧ placed k b w act (2 ^ c) = true
  | 0, _, h => absurd h (by show ¬ (false = true); simp)
  | f + 1, fr, h => by
    have h' : (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (tries k b w act f (Nat.xor fr (low fr))) true
      (placed k b w act (low fr))) false (Nat.beq fr 0)) = true := h
    rw [brec, brec, beq_e] at h'
    simp only [decide_eq_true_eq] at h'
    split_ifs at h' with h0 h1
    · obtain ⟨c, h2, h3⟩ := low_spec fr h0
      exact ⟨c, h3, h2 ▸ h1⟩
    · obtain ⟨c, h2, h3⟩ := low_spec fr h0
      obtain ⟨c', h4, h5⟩ := tries_ok f _ h'
      refine ⟨c', ?_, h5⟩
      rw [xor_e, Nat.testBit_xor, h2, Nat.testBit_two_pow] at h4
      by_cases e : c = c'
      · rw [← e]; exact h3
      · simpa [e] using h4

theorem fld_R6 (i : ℕ) : fld i 0x20010008004002001 = if i < 6 then 1 else 0 := by
  by_cases h : i < 6
  · interval_cases i <;> decide
  · have : 0x20010008004002001 / 8192 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (b := 8192 ^ 6) (by decide)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [fld, this, h]

theorem G6_bits {c : ℕ} (h : (0x20010008004002001000 : ℕ).testBit c = true) : ∃ k < 6, c = 13 * k + 12 := by
  by_cases hc : c < 80
  · have key : ∀ c < 80, (0x20010008004002001000 : ℕ).testBit c = true → ∃ k < 6, c = 13 * k + 12 := by decide +kernel
    exact key c hc h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 80) (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at h
    exact absurd h (by simp)

theorem freeOf_ok {b w a c : ℕ} (hb : b < 4096) (h : (freeOf b w a).testBit c = true) :
    a.testBit c = true ∧ ∀ k < 6, c = 13 * k + 12 → fld k w &&& b = 0 := by
  have h' : (a ^^^ (((w &&& (b * 0x20010008004002001)) + 4095 * 0x20010008004002001) &&& a)).testBit c = true := h
  rw [Nat.testBit_xor, Nat.testBit_and] at h'
  have h1 : a.testBit c = true := by
    by_contra hh; rw [Bool.not_eq_true] at hh; rw [hh] at h'; simp at h'
  refine ⟨h1, fun k hk hc => ?_⟩
  rw [h1] at h'
  have h2 : ((w &&& (b * 0x20010008004002001)) + 4095 * 0x20010008004002001).testBit c = false := by simpa using h'
  have e1 : ∀ i, fld i (b * 0x20010008004002001) = b * fld i 0x20010008004002001 := fun i =>
    fld_mul b i _ (fun i => by rw [fld_R6]; split_ifs <;> omega)
  have e2 : ∀ i, fld i (4095 * 0x20010008004002001) = 4095 * fld i 0x20010008004002001 := fun i =>
    fld_mul 4095 i _ (fun i => by rw [fld_R6]; split_ifs <;> omega)
  have e3 : ∀ i, fld i (w &&& (b * 0x20010008004002001)) ≤ 4095 := fun i => by
    rw [fld_and, e1, fld_R6]; refine Nat.and_le_right.trans ?_; split_ifs <;> omega
  have e4 := fld_add k (w &&& (b * 0x20010008004002001)) (4095 * 0x20010008004002001) (fun i => by
    have := e3 i; rw [e2, fld_R6]; split_ifs <;> omega)
  rw [hc, ← tb_fld k _ (by norm_num : 12 < 13), tb12 (fld_lt _ _), e4, e2, fld_R6, if_pos hk, fld_and, e1, fld_R6, if_pos hk, Nat.mul_one] at h2
  have := of_decide_eq_false h2
  omega

def cl (w k : ℕ) : Finset V := pts (fld k w)
theorem mem_cl {w k : ℕ} {i : V} : i ∈ cl w k ↔ w.testBit (13 * k + i.val) = true := by
  rw [cl, mem_pts, tb_fld k w (by omega)]

theorem place_ok {lim : ℕ} {k : ℕ → ℕ → Bool} (hlim : ∀ c, lim.testBit c = true → ∃ k < 6, c = 13 * k + 12) :
    ∀ (l : List ℕ) (w act : ℕ), (∀ b ∈ l, b < 4096) → place lim k l w act = true →
    ∃ (col : ℕ → ℕ) (w' act' : ℕ), k w' act' = true ∧ (∀ i, cl w i ⊆ cl w' i) ∧
      (∀ b ∈ l, (col b < 6 ∧ lim.testBit (13 * col b + 12) = true) ∧ Disjoint (pts b) (cl w (col b)) ∧ pts b ⊆ cl w' (col b)) ∧
      ∀ b ∈ l, ∀ b' ∈ l, b ≠ b' → col b = col b' → Disjoint (pts b) (pts b')
  | [], w, act, _, h => ⟨fun _ => 0, w, act, h, fun _ => Subset.refl _, by simp, by simp⟩
  | b :: l, w, act, hl, h => by
    have h' : tries (place lim k l) b w act 7 (freeOf b w (act &&& lim)) = true := h
    obtain ⟨c, h1, h2⟩ := tries_ok _ _ h'
    have hb := hl b List.mem_cons_self
    obtain ⟨h3, h4⟩ := freeOf_ok hb h1
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    obtain ⟨t, ht, rfl⟩ := hlim c h3.2
    have h5 := h4 t ht rfl
    have h2' : place lim k l (w ||| ((b * 2 ^ (13 * t + 12)) >>> 12)) (Nat.lor act (Nat.shiftLeft (2 ^ (13 * t + 12)) 13)) = true := h2
    rw [show (b * 2 ^ (13 * t + 12)) >>> 12 = b * 2 ^ (13 * t) by
      rw [Nat.shiftRight_eq_div_pow, pow_add, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by norm_num)] at h2'
    obtain ⟨col, w', act', g1, g2, g3, g4⟩ := place_ok hlim l _ _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h2'
    have e1 : ∀ i, cl w i ⊆ cl (w ||| b * 2 ^ (13 * t)) i := fun i j hj => by
      rw [mem_cl] at hj ⊢; rw [Nat.testBit_or, hj]; rfl
    have e2 : pts b ⊆ cl (w ||| b * 2 ^ (13 * t)) t := fun j hj => by
      rw [mem_pts] at hj; rw [mem_cl, Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [hj]
    have e3 : Disjoint (pts b) (cl w t) := by
      rw [Finset.disjoint_left]; intro j hj hj'
      rw [mem_pts] at hj
      rw [cl, mem_pts] at hj'
      have := congrArg (fun x => Nat.testBit x j.val) h5
      simp only [Nat.testBit_and, hj, hj', Nat.zero_testBit] at this
      exact absurd this (by simp)
    refine ⟨fun x => if x = b then t else col x, w', act', g1, fun i => (e1 i).trans (g2 i), ?_, ?_⟩
    · intro x hx
      by_cases e : x = b
      · simp only [e, if_true]; exact ⟨⟨ht, h3.2⟩, e3, e2.trans (g2 t)⟩
      · simp only [e, if_false]
        obtain ⟨a1, a2, a3⟩ := g3 x ((List.mem_cons.mp hx).resolve_left e)
        exact ⟨a1, disjoint_of_subset_right (e1 _) a2, a3⟩
    · intro x hx y hy hxy he
      by_cases e : x = b
      · have e' : y ≠ b := fun e' => hxy (e.trans e'.symm)
        simp only [e, if_true, e', if_false] at he
        rw [e]
        exact (disjoint_of_subset_right (he ▸ e2) (g3 y ((List.mem_cons.mp hy).resolve_left e')).2.1).symm
      · have hx' := (List.mem_cons.mp hx).resolve_left e
        by_cases e' : y = b
        · simp only [e, if_false, e', if_true] at he
          rw [e']
          exact disjoint_of_subset_right (he ▸ e2) (g3 x hx').2.1
        · simp only [e, if_false, e'] at he
          exact g4 x hx' y ((List.mem_cons.mp hy).resolve_left e') hxy he

theorem ONE_bits {j : ℕ} (h : ONE.testBit j = true) : ∃ i < 12, j = 13 * i := by
  by_cases hc : j < 156
  · have key : ∀ j < 156, ONE.testBit j = true → ∃ i < 12, j = 13 * i := by decide +kernel
    exact key j hc h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 156) (by decide) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at h
    exact absurd h (by simp)
theorem fld_ONE {i : ℕ} (h : i < 12) : fld i ONE = 1 := by interval_cases i <;> decide

def Cl (D : ℕ) (i : V) : Prop := ∀ j : V, Dc D i j
theorem full_e (D : ℕ) : full D = 4096 * (((D + ONE) >>> 12) &&& ONE) := by
  show (D + ONE) &&& 0x800400200100080040020010008004002001000 = _
  apply Nat.eq_of_testBit_eq; intro j
  rw [show (0x800400200100080040020010008004002001000 : ℕ) = 4096 * ONE by decide, show (4096 : ℕ) = 2 ^ 12 by norm_num,
    Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : 12 ≤ j
  · rw [show 12 + (j - 12) = j by omega]; simp [h]
  · simp [h]
theorem sp_ONE {x : ℕ} : ∃ m < 4096, x &&& ONE = sp m ∧ ∀ i < 12, m.testBit i = x.testBit (13 * i) := by
  refine ⟨Nat.ofBits (n := 12) (fun i => x.testBit (13 * i.val)), Nat.ofBits_lt_two_pow _, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    have hm : Nat.ofBits (n := 12) (fun i => x.testBit (13 * i.val)) < 4096 := Nat.ofBits_lt_two_pow _
    set m := Nat.ofBits (n := 12) (fun i => x.testBit (13 * i.val)) with hmd
    by_cases hj : ONE.testBit j = true
    · obtain ⟨i, hi, rfl⟩ := ONE_bits hj
      have h1 := tb_fld i (sp m) (by norm_num : 0 < 13)
      rw [fld_eq, sp_row hm hi, Nat.add_zero] at h1
      rw [Nat.testBit_and, hj, Bool.and_true, ← h1, hmd, Nat.testBit_ofBits_lt _ _ hi]
      cases x.testBit (13 * i) <;> simp
    · rw [Bool.not_eq_true] at hj
      show _ = ((_ : ℕ) &&& ONE).testBit j
      rw [Nat.testBit_and, Nat.testBit_and, hj, Bool.and_false, Bool.and_false]
  · intro i hi; rw [Nat.testBit_ofBits_lt _ _ hi]
theorem gather_chk : allN (fun u => allN (fun v => Nat.beq (gather (Nat.mul 4096 (sp (Nat.add (Nat.mul 64 u) v))))
    (Nat.add (Nat.mul 64 u) v)) 64) 64 = true := by decide +kernel
theorem gather_sp {m : ℕ} (hm : m < 4096) : gather (4096 * sp m) = m := by
  obtain ⟨h1, h2, h3⟩ := split64 hm
  have h := Nat.eq_of_beq_eq_true (allN_spec (allN_spec gather_chk _ h1) _ h2)
  rw [h3] at h; exact h
theorem gather_ok {D : ℕ} (hg : ∀ i : V, D.testBit (13 * i.val + 12) = false) {i : V}
    (h : (gather (full D)).testBit i.val = true) : Cl D i := by
  obtain ⟨m, hm, h1, h2⟩ := sp_ONE (x := (D + ONE) >>> 12)
  rw [full_e, h1, gather_sp hm, h2 i.val i.2, Nat.testBit_shiftRight, Nat.add_comm 12, ← tb_fld i.val _ (by norm_num : 12 < 13),
    tb12 (fld_lt _ _)] at h
  have h3 := of_decide_eq_true h
  have h5 : ∀ k < 12, fld k D ≤ 4095 := fun k hk => by
    have := hg ⟨k, hk⟩
    rw [← tb_fld k D (by norm_num : 12 < 13), tb12 (fld_lt _ _)] at this
    have := of_decide_eq_false this; omega
  rw [fld_add i.val D ONE (fun k => by
    by_cases hk : k < 12
    · have := h5 k hk; have := fld_one k; omega
    · have h6 : ONE / 8192 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (b := 8192 ^ 12) (by decide)
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hk)))
      have : fld k ONE = 0 := by simp [fld, h6]
      rw [this]; exact fld_lt k D), fld_ONE i.2] at h3
  have h4 : fld i.val D = 4095 := by have := h5 i.val i.2; omega
  intro j
  show D.testBit _ = true
  rw [← tb_fld i.val D (by omega : j.val < 13), h4, tb_4095]; simp
theorem opens_ok {D : ℕ} (hg : ∀ i : V, D.testBit (13 * i.val + 12) = false) {m : ℕ} (h : m &&& opens D = 0) {i : V}
    (hi : i ∈ pts m) : Cl D i := by
  apply gather_ok hg
  rw [mem_pts] at hi
  have h1 := congrArg (fun x => Nat.testBit x i.val) h
  simp only [opens, xor_e, Nat.testBit_and, Nat.testBit_xor, hi, tb_4095, i.2, decide_true, Nat.zero_testBit, Bool.true_and,
    Bool.true_xor] at h1
  simpa using h1

theorem mem_openOf {nC : ℕ} {b : ℕ} : ∀ {l : List ℕ}, b ∈ openOf nC l ↔ b ∈ l ∧ b &&& nC ≠ 0
  | [] => by simp [openOf]
  | c :: l => by
    have e : openOf nC (c :: l) = if c &&& nC = 0 then openOf nC l else c :: openOf nC l := by
      show (Bool.rec (motive := fun _ => List ℕ) (c :: openOf nC l) (openOf nC l) (Nat.beq (Nat.land c nC) 0)) = _
      rw [brec, beq_e]; simp only [decide_eq_true_eq]; rfl
    rw [e]; split_ifs with h
    · rw [mem_openOf, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h h2
        · exact ⟨h1, h2⟩
    · rw [List.mem_cons, mem_openOf, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
theorem mem_closedOf {nC : ℕ} {b : ℕ} : ∀ {l : List ℕ}, b ∈ closedOf nC l ↔ b ∈ l ∧ b &&& nC = 0
  | [] => by simp [closedOf]
  | c :: l => by
    have e : closedOf nC (c :: l) = if c &&& nC = 0 then c :: closedOf nC l else closedOf nC l := by
      show (Bool.rec (motive := fun _ => List ℕ) (closedOf nC l) (c :: closedOf nC l) (Nat.beq (Nat.land c nC) 0)) = _
      rw [brec, beq_e]; simp only [decide_eq_true_eq]; rfl
    rw [e]; split_ifs with h
    · rw [List.mem_cons, mem_closedOf, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [mem_closedOf, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

theorem not_Uk {S : Finset (Finset V)} {bl : List ℕ} {a : Finset V} (ha : a ∈ S) (h : a ∉ Uk S bl) : ∃ m ∈ bl, pts m = a := by
  by_contra hh; push Not at hh; exact h (mem_Uk.mpr ⟨ha, hh⟩)

theorem closed_not {S : Finset (Finset V)} {bl : List ℕ} {r D q s : ℕ} (hS : Sys S) (hC : Cmp S bl r D q s)
    {a : Finset V} (ha : a ∈ Uk S bl) {i : V} (hi : i ∈ a) (hc : Cl D i) : False := by
  have h1 : 1 < a.card := by rcases hS.card a (mem_Uk.mp ha).1 with h | h <;> omega
  obtain ⟨j, hj, hji⟩ := exists_mem_ne h1 i
  exact hC.un a ha i j hi hj hji.symm (hc j)

theorem paint_ok {S : Finset (Finset V)} {bl : List ℕ} {r D n q s : ℕ} (hS : Sys S) (hi : Inv bl D n)
    (hC : Cmp S bl r D q s) (h : paint bl (opens D) r = true) : Col S := by
  have h' : (Bool.rec (motive := fun _ => Bool) false
    (place (((4096 <<< (13 * (6 - r))) - 1) &&& 0x20010008004002001000)
      (place 0x20010008004002001000 (fun _ _ => true) (closedOf (opens D) bl)) (openOf (opens D) bl) 0
      (Nat.lor 4096 (4096 <<< (13 * (6 - r))))) (Nat.ble r 3)) = true := h
  rw [brec, ble_e] at h'
  simp only [decide_eq_true_eq] at h'
  split_ifs at h' with hr
  have hlt : ∀ b ∈ bl, b < 4096 := fun b hb => lt12 hi.le (hi.lt b hb)
  have hpw : (4096 <<< (13 * (6 - r))) - 1 = 2 ^ (13 * (6 - r) + 12) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ _)]
  rw [hpw] at h'
  obtain ⟨col1, w1, act1, a1, a2, a3, a4⟩ := place_ok (fun c hc => by
    rw [Nat.testBit_and, Bool.and_eq_true] at hc; exact G6_bits hc.2) _ _ _
    (fun b hb => hlt b (mem_openOf.mp hb).1) h'
  obtain ⟨col2, w2, act2, _, b2, b3, b4⟩ := place_ok (fun c hc => G6_bits hc) _ _ _
    (fun b hb => hlt b (mem_closedOf.mp hb).1) a1
  let e : Uk S bl ≃ Fin r := equivFinOfCardEq hC.cr
  classical
  let c : Finset V → ℕ := fun a => if h : a ∈ Uk S bl then 6 - r + (e ⟨a, h⟩).val else
    if h : ∃ m ∈ bl, pts m = a then (if h.choose &&& opens D = 0 then col2 h.choose else col1 h.choose) else 0
  have hc : ∀ a ∈ S, (∃ h : a ∈ Uk S bl, c a = 6 - r + (e ⟨a, h⟩).val) ∨
      (∃ m ∈ closedOf (opens D) bl, pts m = a ∧ c a = col2 m) ∨ (∃ m ∈ openOf (opens D) bl, pts m = a ∧ c a = col1 m) := by
    intro a ha
    by_cases h1 : a ∈ Uk S bl
    · exact Or.inl ⟨h1, dif_pos h1⟩
    · have h2 := not_Uk ha h1
      obtain ⟨h3, h4⟩ := h2.choose_spec
      have h5 : c a = if h2.choose &&& opens D = 0 then col2 h2.choose else col1 h2.choose := by
        show (if h : a ∈ Uk S bl then _ else _) = _
        rw [dif_neg h1, dif_pos h2]
      by_cases h6 : h2.choose &&& opens D = 0
      · rw [if_pos h6] at h5; exact Or.inr (Or.inl ⟨_, mem_closedOf.mpr ⟨h3, h6⟩, h4, h5⟩)
      · rw [if_neg h6] at h5; exact Or.inr (Or.inr ⟨_, mem_openOf.mpr ⟨h3, h6⟩, h4, h5⟩)
  have k1 : ∀ m ∈ openOf (opens D) bl, col1 m < 6 - r := fun m hm => by
    have := (a3 m hm).1.2
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one] at this
    have := of_decide_eq_true this.1; omega
  have UC : ∀ a ∈ Uk S bl, ∀ m ∈ closedOf (opens D) bl, Disjoint a (pts m) := fun a ha m hm => by
    rw [Finset.disjoint_left]
    exact fun i h1 h2 => closed_not hS hC ha h1 (opens_ok hi.guard (mem_closedOf.mp hm).2 h2)
  have CO : ∀ m ∈ closedOf (opens D) bl, ∀ m' ∈ openOf (opens D) bl, col2 m = col1 m' → Disjoint (pts m) (pts m') :=
    fun m hm m' hm' he => disjoint_of_subset_right (he ▸ (a3 m' hm').2.2) (b3 m hm).2.1
  refine ⟨c, fun a ha => ?_, fun a ha a' ha' hne he => ?_⟩
  · rcases hc a ha with ⟨h1, h2⟩ | ⟨m, h1, _, h2⟩ | ⟨m, h1, _, h2⟩
    · have := (e ⟨a, h1⟩).2; omega
    · rw [h2]; exact (b3 m h1).1.1
    · rw [h2]; exact (a3 m h1).1.1
  · rcases hc a ha with ⟨h1, h2⟩ | ⟨m, h1, h3, h2⟩ | ⟨m, h1, h3, h2⟩ <;>
    rcases hc a' ha' with ⟨h1', h2'⟩ | ⟨m', h1', h3', h2'⟩ | ⟨m', h1', h3', h2'⟩
    · exact absurd (congrArg Subtype.val (e.injective (Fin.ext (by omega : (e ⟨a, h1⟩).val = (e ⟨a', h1'⟩).val)))) hne
    · rw [← h3']; exact UC a h1 m' h1'
    · have := k1 m' h1'; omega
    · rw [← h3]; exact (UC a' h1' m h1).symm
    · rw [← h3, ← h3']; exact b4 m h1 m' h1' (fun e => hne (by rw [← h3, ← h3', e])) (by rw [← h2, ← h2', he])
    · rw [← h3, ← h3']; exact CO m h1 m' h1' (by rw [← h2, ← h2', he])
    · have := k1 m h1; omega
    · rw [← h3, ← h3']; exact (CO m' h1' m h1 (by rw [← h2, ← h2', he])).symm
    · rw [← h3, ← h3']; exact a4 m h1 m' h1' (fun e => hne (by rw [← h3, ← h3', e])) (by rw [← h2, ← h2', he])

theorem all_ok : (∀ i j : V, Dc 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff i j) ∧
    ∀ i : V, (0x7ffbffdffefff7ffbffdffefff7ffbffdffefff : ℕ).testBit (13 * i.val + 12) = false := by decide +kernel

theorem kids_ok (p : V) : ∀ f, HG (kids p.val f) p.val
  | 0 => fun _ _ _ _ _ _ _ _ _ => ⟨.bad, List.mem_singleton_self _, trivial⟩
  | f + 1 => by
    intro bl r D n q s acc hp hh
    show Good (Bool.rec (motive := fun _ => List St) (stage (kids p.val f) p.val bl r D n q s (Nat.xor 4095 (row D p.val))
      (Nat.land (Nat.xor 4095 (row D p.val)) (Nat.pred (bit n))) acc) (St.mk bl 0 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff n q 0 :: acc) (Nat.beq r 0))
    rw [brec, beq_e]; simp only [decide_eq_true_eq]
    split_ifs with h0
    · rcases hh with hh | ⟨S, hS, hc, hi, hC⟩
      · exact hh.tail
      · refine Good.head ⟨S, hS, hc, ⟨hi.le, hi.lt, fun i j _ => all_ok.1 j i, fun i => all_ok.1 i i, all_ok.2, fun σ _ i j _ => all_ok.1 _ _⟩,
          ⟨hC.sub, by rw [hC.cr, h0], hC.cq, fun b hb => ?_, ?_⟩⟩
        · have := hC.cr; rw [h0, card_eq_zero] at this; rw [this] at hb; exact absurd hb (notMem_empty _)
        · rw [show Fr S bl 0x7ffbffdffefff7ffbffdffefff7ffbffdffefff = ∅ from
            filter_eq_empty_iff.mpr (fun x _ h => h.1 (all_ok.1 _ _))]; simp
    · unfold stage
      rw [brec, beq_e]; simp only [decide_eq_true_eq]
      have e : Nat.pred (bit n) = 2 ^ n - 1 := by show (1 <<< n) - 1 = _; rw [Nat.one_shiftLeft]
      have hold : ∀ j : V, (Nat.land (Nat.xor 4095 (row D p.val)) (Nat.pred (bit n))).testBit j.val = true ↔ ¬ Dc D p j ∧ j.val < n := by
        intro j
        rw [e, land_e, Nat.testBit_and, tb_und j.2, Nat.testBit_two_pow_sub_one]; simp [Dc]
      split_ifs with h1
      · refine last_ok (kids_ok p f) hp hh (fun j hj => ?_)
        by_contra h2
        have := (hold j).mpr ⟨h2, hj⟩
        rw [h1, Nat.zero_testBit] at this; exact absurd this (by simp)
      · have hlt : Nat.land (Nat.xor 4095 (row D p.val)) (Nat.pred (bit n)) < 4096 :=
          lt_of_le_of_lt Nat.and_le_left (und_lt D p.val)
        have h2 := (ctz_spec hlt h1).1
        have h3 := ctz_lt hlt
        have h4 := (hold ⟨_, h3⟩).mp h2
        exact split_ok (a := ⟨_, h3⟩) (kids_ok p f) hp h4.2 h4.1 hh

theorem allSt_ok {g : St → Bool} : ∀ {l : List St}, allSt g l = true → ∀ c ∈ l, g c = true
  | [], _, c, hc => absurd hc (List.not_mem_nil)
  | t :: l, h, c, hc => by
    have h' : (Bool.rec (motive := fun _ => Bool) false (allSt g l) (g t)) = true := h
    rw [brec] at h'
    split_ifs at h' with h1
    rcases List.mem_cons.mp hc with e | e
    · rw [e]; exact h1
    · exact allSt_ok h' c e

theorem descend_ok {g : List St → Bool} {bl : List ℕ} {r D n q s p : ℕ} (h : descend g bl r D n q s p = true)
    (ha : Alive (.mk bl r D n q s)) : ∃ l, Good l ∧ g l = true := by
  unfold descend at h
  rw [brec, ble_e] at h; simp only [decide_eq_true_eq] at h
  split_ifs at h with h1
  obtain ⟨S, hS, hc, hi, hC⟩ := ha
  have hp : p < n := not_le.mp h1
  exact ⟨_, kids_ok ⟨p, hp.trans_le hi.le⟩ 40 bl r D n q s [] hp (Or.inr ⟨S, hS, hc, hi, hC⟩), h⟩

theorem node_ok : ∀ (d : ℕ) (st : St), node d st = true → ¬ Alive st
  | 0, _, h => absurd h (by show ¬ (false = true); simp)
  | d + 1, .bad, h => absurd h (by show ¬ (false = true); simp)
  | d + 1, .mk bl r D n q s, h => by
    intro ha
    have h' : visit (node d) bl r D n q s = true := h
    unfold visit at h'
    rw [brec] at h'
    split_ifs at h' with h1
    · obtain ⟨S, hS, hc, hi, hC⟩ := ha
      exact hc (paint_ok hS hi hC h1)
    · obtain ⟨l, ⟨t, ht, hta⟩, hl⟩ := descend_ok h' ha
      exact node_ok d t (allSt_ok hl t ht) hta

theorem allB_ok {g : ℕ → Bool} : ∀ {l : List ℕ}, allB g l = true → ∀ c ∈ l, g c = true
  | [], _, c, hc => absurd hc (List.not_mem_nil)
  | t :: l, h, c, hc => by
    have h' : (Bool.rec (motive := fun _ => Bool) false (allB g l) (g t)) = true := h
    rw [brec] at h'
    split_ifs at h' with h1
    rcases List.mem_cons.mp hc with e | e
    · rw [e]; exact h1
    · exact allB_ok h' c e
theorem anyB_ok {g : ℕ → Bool} : ∀ {l : List ℕ}, anyB g l = true → ∃ c ∈ l, g c = true
  | [], h => absurd h (by show ¬ (false = true); simp)
  | t :: l, h => by
    have h' : (Bool.rec (motive := fun _ => Bool) (anyB g l) true (g t)) = true := h
    rw [brec] at h'
    split_ifs at h' with h1
    · exact ⟨t, List.mem_cons_self, h1⟩
    · obtain ⟨c, hc, h2⟩ := anyB_ok h'; exact ⟨c, List.mem_cons_of_mem _ hc, h2⟩

theorem sp_4095 : ONE = sp 4095 := by decide
theorem diag_ok : ∀ i : V, ∀ j : Fin 13, (0x400100040010004001000400100040010004001 : ℕ).testBit (13 * i.val + j.val) = decide (i.val = j.val) := by
  decide +kernel
theorem tb_pairs {i : V} {j : ℕ} (hj : j < 13) : ∀ {bl : List ℕ}, (∀ m ∈ bl, m < 4096) →
    ((pairsOf bl).testBit (13 * i.val + j) = true ↔ ∃ m ∈ bl, m.testBit i.val = true ∧ m.testBit j = true)
  | [], _ => by
    show (0 : ℕ).testBit _ = true ↔ _
    simp
  | b :: bl, h => by
    show (sq b ||| pairsOf bl).testBit _ = true ↔ _
    rw [Nat.testBit_or, tb_sq (h b List.mem_cons_self) i.2 hj, Bool.or_eq_true, Bool.and_eq_true,
      tb_pairs hj (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    simp
theorem tb_mkD {bl : List ℕ} {C : ℕ} (hbl : ∀ m ∈ bl, m < 4096) (hC : C < 4096) {i : V} {j : ℕ} (hj : j < 13) :
    (mkD bl C).testBit (13 * i.val + j) = true ↔ i.val = j ∨ (∃ m ∈ bl, m.testBit i.val = true ∧ m.testBit j = true) ∨
      (C.testBit i.val = true ∧ j < 12) ∨ C.testBit j = true := by
  show ((0x400100040010004001000400100040010004001 ||| pairsOf bl) ||| ((4095 * sp C) ||| (C * ONE))).testBit _ = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, diag_ok i ⟨j, hj⟩, sp_4095, tb_mulsp (by norm_num) hC i.2 hj,
    tb_mulsp hC (by norm_num) i.2 hj, tb_4095, tb_4095, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, tb_pairs hj hbl]
  simp [or_assoc]
theorem Dc_mkD {bl : List ℕ} {C : ℕ} (hbl : ∀ m ∈ bl, m < 4096) (hC : C < 4096) {i j : V} :
    Dc (mkD bl C) i j ↔ i = j ∨ (∃ m ∈ bl, i ∈ pts m ∧ j ∈ pts m) ∨ C.testBit i.val = true ∨ C.testBit j.val = true := by
  unfold Dc; rw [tb_mkD hbl hC (by omega)]; simp [mem_pts, Fin.ext_iff]

theorem undec_e (D : ℕ) : ∀ n, undec D n = ∑ i ∈ range n, pop (Nat.xor 4095 (row D i))
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← undec_e D n]; exact Nat.add_comm (pop _) (undec D n)
theorem undec_card (D : ℕ) : undec D 12 = (univ.filter (fun p : V × V => ¬ Dc D p.1 p.2)).card := by
  rw [undec_e, card_filter, ← univ_product_univ, sum_product, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [pop_card (und_lt D i.val), ← card_filter]
  congr 1; ext j; rw [mem_und]; simp

theorem wf_ok {x : ℕ} (h : wf x = true) : sN x ≤ 12 ∧ sC x < 2 ^ sN x ∧ (∀ b ∈ sB x, b < 2 ^ sN x) ∧
    undec (mkD (sB x) (sC x)) 12 ≤ 6 * (sR x + sQ x) + 2 * sS x := by
  unfold wf at h
  rw [brec, brec, brec, ble_e, ble_e, ble_e] at h
  simp only [decide_eq_true_eq] at h
  have e : bit (sN x) = 2 ^ sN x := by show 1 <<< _ = _; rw [Nat.one_shiftLeft]
  split_ifs at h with h1 h2 h3
  rw [e] at h2
  refine ⟨h1, h2, fun b hb => ?_, of_decide_eq_true h⟩
  have := allB_ok h3 b hb
  rw [ble_e, e] at this; exact of_decide_eq_true this

theorem alive_of {S : Finset (Finset V)} {x : ℕ} (hS : Sys S) (hc : ¬ Col S) (hw : wf x = true)
    (hsub : ∀ m ∈ sB x, pts m ∈ S)
    (hcl : ∀ b ∈ S, ∀ i ∈ b, (sC x).testBit i.val = true → ∃ m ∈ sB x, pts m = b)
    (hr : (Uk S (sB x)).card = sR x) (hq : ((Uk S (sB x)).filter (fun b => b.card = 4)).card = sQ x) : Alive (stOf x) := by
  obtain ⟨w1, w2, w3, w4⟩ := wf_ok hw
  have hbl : ∀ m ∈ sB x, m < 4096 := fun m hm => lt12 w1 (w3 m hm)
  have hCl := lt12 w1 w2
  have hD : ∀ i j, Dc (mkD (sB x) (sC x)) i j ↔ _ := fun i j => Dc_mkD hbl hCl
  have hun : ∀ b ∈ Uk S (sB x), ∀ i j, i ∈ b → j ∈ b → i ≠ j → ¬ Dc (mkD (sB x) (sC x)) i j := by
    intro b hb i j hib hjb hij hd
    obtain ⟨hb1, hb2⟩ := mem_Uk.mp hb
    rcases (hD i j).mp hd with h | ⟨m, hm, h1, h2⟩ | h | h
    · exact hij h
    · exact hb2 m hm (hS.lin _ (hsub m hm) b hb1 i j hij h1 h2 hib hjb)
    · obtain ⟨m, hm, h1⟩ := hcl b hb1 i hib h; exact hb2 m hm h1
    · obtain ⟨m, hm, h1⟩ := hcl b hb1 j hjb h; exact hb2 m hm h1
  have tbF : ∀ {m : ℕ} {i : V}, m < 2 ^ sN x → ¬ i.val < sN x → m.testBit i.val = false := fun hm hi =>
    Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
  refine ⟨S, hS, hc, ⟨w1, w3, ?_, ?_, ?_, ?_⟩, ⟨hsub, hr, hq, hun, ?_⟩⟩
  · intro i j; rw [hD, hD]
    rintro (h | ⟨m, hm, h1, h2⟩ | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨m, hm, h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · intro i; exact (hD i i).mpr (Or.inl rfl)
  · intro i
    rw [← Bool.not_eq_true, tb_mkD hbl hCl (by norm_num)]
    rintro (h | ⟨m, hm, h1, h2⟩ | h | h)
    · omega
    · rw [tb_ge (hbl m hm) (le_refl 12)] at h2; exact absurd h2 (by simp)
    · omega
    · rw [tb_ge hCl (le_refl 12)] at h; exact absurd h (by simp)
  · intro σ hσ i j; rw [hD, hD]
    have hfix : ∀ {m : ℕ} {i : V}, m < 2 ^ sN x → m.testBit i.val = true → σ i = i := fun hm hi => hσ _ (by
      by_contra hh; rw [tbF hm hh] at hi; exact absurd hi (by simp))
    rintro (h | ⟨m, hm, h1, h2⟩ | h | h)
    · exact Or.inl (by rw [h])
    · rw [mem_pts] at h1 h2
      exact Or.inr (Or.inl ⟨m, hm, by rw [hfix (w3 m hm) h1]; exact mem_pts.mpr h1, by rw [hfix (w3 m hm) h2]; exact mem_pts.mpr h2⟩)
    · exact Or.inr (Or.inr (Or.inl (by rw [hfix w2 h]; exact h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hfix w2 h]; exact h)))
  · set D := mkD (sB x) (sC x) with hDd
    set U := univ.filter (fun p : V × V => ¬ Dc D p.1 p.2) with hU
    have hUc : U.card ≤ 6 * (sR x + sQ x) + 2 * sS x := by rw [hU, ← undec_card]; exact w4
    set W := (Uk S (sB x)).biUnion (fun b => b.offDiag) with hW
    have hWc : W.card = 6 * (sR x + sQ x) := by
      rw [hW, card_biUnion]
      · have h1 : ∀ b ∈ Uk S (sB x), b.offDiag.card = 6 + (if b.card = 4 then 6 else 0) := by
          intro b hb; rw [offDiag_card]
          rcases hS.card b (mem_Uk.mp hb).1 with h | h <;> rw [h] <;> rfl
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, ← sum_filter, sum_const, hr, hq]; simp; ring
      · intro b hb b' hb' hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        rw [mem_offDiag] at h1 h2
        exact hne (hS.lin b (mem_Uk.mp hb).1 b' (mem_Uk.mp hb').1 i j h1.2.2 h1.1 h1.2.1 h2.1 h2.2.1)
    have hdis : Disjoint (Fr S (sB x) D) W := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      obtain ⟨b, hb, h3⟩ := mem_biUnion.mp h2
      rw [mem_offDiag] at h3
      exact (mem_Fr.mp h1).2 b hb ⟨h3.1, h3.2.1⟩
    have hsubU : Fr S (sB x) D ∪ W ⊆ U := by
      rintro ⟨i, j⟩ h1
      rw [hU, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.mp h1 with h1 | h1
      · exact (mem_Fr.mp h1).1
      · obtain ⟨b, hb, h3⟩ := mem_biUnion.mp h1
        rw [mem_offDiag] at h3
        exact hun b hb i j h3.1 h3.2.1 h3.2.2
    have h5 := card_le_card hsubU
    rw [card_union_of_disjoint hdis] at h5
    omega

def dg (pi c : ℕ) : ℕ := Nat.land (Nat.shiftRight pi (Nat.mul 4 c)) 15
theorem img_succ (pi f m : ℕ) : img pi (f + 1) m =
    if m = 0 then 0 else (bit (dg pi (ctz m)) ||| img pi f (Nat.xor m (bit (ctz m)))) := by
  have h : img pi (f + 1) m = Bool.rec (motive := fun _ => ℕ) (bit (dg pi (ctz m)) ||| img pi f (Nat.xor m (bit (ctz m)))) 0 (Nat.beq m 0) := rfl
  rw [h, brec, beq_e]; simp only [decide_eq_true_eq]
theorem img_ok (pi : ℕ) : ∀ (f m : ℕ), m < 4096 → (pts m).card < f → ∀ j,
    (img pi f m).testBit j = true ↔ ∃ c ∈ pts m, dg pi c.val = j
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, m, hm, hf, j => by
    rw [img_succ]; split_ifs with h0
    · rw [Nat.zero_testBit]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨c, hc, _⟩; rw [mem_pts, h0, Nat.zero_testBit] at hc; exact absurd hc (by simp)
    · obtain ⟨h1, h2⟩ := ctz_spec hm h0
      have h3 := ctz_lt hm
      have hx : pts (Nat.xor m (bit (ctz m))) = (pts m).erase ⟨ctz m, h3⟩ := by
        ext i; rw [mem_erase, mem_pts, mem_pts, xor_e, Nat.testBit_xor, tb_bit, ne_eq, Fin.ext_iff]
        by_cases h4 : ctz m = i.val
        · rw [← h4, h1]; simp
        · have h5 : ¬ i.val = ctz m := fun h => h4 h.symm
          rw [decide_eq_false h4]; simp [h5]
      have hmem : (⟨ctz m, h3⟩ : V) ∈ pts m := mem_pts.mpr h1
      have hlt : Nat.xor m (bit (ctz m)) < 4096 := Nat.xor_lt_two_pow (n := 12) hm (bit_lt h3)
      rw [Nat.testBit_or, Bool.or_eq_true, img_ok pi f _ hlt (by rw [hx, card_erase_of_mem hmem]; have := card_pos.mpr ⟨_, hmem⟩; omega) j,
        hx, tb_bit, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨c, hc, h⟩)
        · exact ⟨_, hmem, h⟩
        · exact ⟨c, mem_of_mem_erase hc, h⟩
      · rintro ⟨c, hc, h⟩
        by_cases h4 : c = ⟨ctz m, h3⟩
        · rw [h4] at h; exact Or.inl h
        · exact Or.inr ⟨c, mem_erase.mpr ⟨h4, hc⟩, h⟩

theorem perm_ok {pi : ℕ} (h : img pi 13 4095 = 4095) : ∃ σ : Equiv.Perm V, ∀ m < 4096, pts (img pi 13 m) = mv σ (pts m) := by
  have hc : ∀ m, (pts m).card < 13 := fun m => lt_of_le_of_lt (card_le_univ _) (by simp)
  have h1 := img_ok pi 13 4095 (by norm_num) (hc _)
  rw [h] at h1
  have hall : ∀ c : V, c ∈ pts 4095 := fun c => by rw [mem_pts, tb_4095]; simp
  have hlt : ∀ c : V, dg pi c.val < 12 := fun c => by
    have := (h1 _).mpr ⟨c, hall c, rfl⟩; rw [tb_4095] at this; exact of_decide_eq_true this
  let φ : V → V := fun c => ⟨dg pi c.val, hlt c⟩
  have hs : Function.Surjective φ := fun j => by
    obtain ⟨c, _, h2⟩ := (h1 j.val).mp (by rw [tb_4095]; simp)
    exact ⟨c, Fin.ext h2⟩
  let σ : Equiv.Perm V := Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨σ, fun m hm => ?_⟩
  ext i
  rw [mem_pts, img_ok pi 13 m hm (hc _), mem_mv]
  constructor
  · rintro ⟨c, hc, h2⟩
    have : σ c = i := Fin.ext h2
    rw [← this, Equiv.symm_apply_apply]; exact hc
  · intro h2
    refine ⟨_, h2, ?_⟩
    have : σ (σ.symm i) = i := σ.apply_symm_apply i
    exact congrArg Fin.val this

theorem fits_ok {bl : List ℕ} {r D n q s x pi : ℕ} (h : fits bl r (gather (full D)) q x pi = true) (hw : wf x = true)
    (ha : Alive (.mk bl r D n q s)) : Alive (stOf x) := by
  unfold fits at h
  rw [brec, brec, brec, brec, brec, beq_e, beq_e, beq_e, beq_e] at h
  simp only [decide_eq_true_eq] at h
  split_ifs at h with h1 h2 h3 h4 h5
  obtain ⟨S, hS, hc, hi, hC⟩ := ha
  obtain ⟨σ, hσ⟩ := perm_ok h1
  have hlt : ∀ b ∈ bl, b < 4096 := fun b hb => lt12 hi.le (hi.lt b hb)
  have f1 : ∀ b ∈ bl, ∃ b' ∈ sB x, img pi 13 b = b' := fun b hb => by
    obtain ⟨b', hb', h6⟩ := anyB_ok (allB_ok h5 b hb); exact ⟨b', hb', Nat.eq_of_beq_eq_true h6⟩
  have f2 : ∀ b' ∈ sB x, ∃ b ∈ bl, img pi 13 b = b' := fun b' hb' => by
    obtain ⟨b, hb, h6⟩ := anyB_ok (allB_ok h b' hb'); exact ⟨b, hb, Nat.eq_of_beq_eq_true h6⟩
  have hU : Uk (mvS σ S) (sB x) = mvS σ (Uk S bl) := by
    ext a; rw [mem_Uk, mem_mvS, mem_mvS, mem_Uk]
    refine and_congr Iff.rfl ⟨fun h6 m hm h7 => ?_, fun h6 m hm h7 => ?_⟩
    · obtain ⟨b', hb', h8⟩ := f1 m hm
      exact h6 b' hb' (by rw [← h8, hσ m (hlt m hm), h7, Equiv.apply_symm_apply])
    · obtain ⟨b, hb, h8⟩ := f2 m hm
      exact h6 b hb (by rw [Equiv.eq_symm_apply, ← h7, ← h8, hσ b (hlt b hb)])
  refine alive_of (S := mvS σ S) (sys_mv hS) (fun hh => hc (col_mv hh)) hw ?_ ?_ ?_ ?_
  · intro b' hb'; obtain ⟨b, hb, h6⟩ := f2 b' hb'
    rw [← h6, hσ b (hlt b hb)]; exact mem_mvS'.mpr (hC.sub b hb)
  · intro b hb i hib hiC
    obtain ⟨a, ha, rfl⟩ := exists_mvS hb
    have hglt : gather (full D) < 4096 := Nat.and_lt_two_pow (n := 12) _ (by norm_num)
    have h6 : (img pi 13 (gather (full D))).testBit i.val = true := by
      have := congrArg (fun x => Nat.testBit x i.val) h4
      simp only [land_e, Nat.testBit_and, hiC, Bool.true_and] at this; exact this
    rw [← mem_pts, hσ _ hglt, mem_mv] at h6
    rw [mem_mv] at hib
    have h7 : a ∉ Uk S bl := fun h7 => closed_not hS hC h7 hib (gather_ok hi.guard (mem_pts.mp h6))
    obtain ⟨m, hm, h8⟩ := not_Uk ha h7
    obtain ⟨b', hb', h9⟩ := f1 m hm
    exact ⟨b', hb', by rw [← h9, hσ m (hlt m hm), h8]⟩
  · rw [hU, mvS, card_map, hC.cr, h2]
  · have : (mvS σ (Uk S bl)).filter (fun b => b.card = 4) = mvS σ ((Uk S bl).filter (fun b => b.card = 4)) := by
      ext b; rw [mem_filter, mem_mvS, mem_mvS, mem_filter]
      have := card_mv σ ((mv σ).symm b); rw [Equiv.apply_symm_apply] at this; rw [this]
    rw [hU, this, mvS, card_map, hC.cq, h3]

/-- A well-formed stored state that no uncolourable system fits. -/
def Dead (x : ℕ) : Prop := wf x = true ∧ ¬ Alive (stOf x)

theorem runOne_ok {x : ℕ} (h : runOne x = true) : Dead x := by
  unfold runOne at h; rw [brec] at h
  split_ifs at h with h1
  exact ⟨h1, node_ok _ _ h⟩
theorem run_ok {T w a : ℕ} : ∀ {k : ℕ}, run T w a k = true → ∀ i, a ≤ i → i < a + k → Dead (item T w i)
  | 0, _, i, h1, h2 => absurd h2 (by omega)
  | k + 1, h, i, h1, h2 => by
    have h' : (Bool.rec (motive := fun _ => Bool) false (run T w a k) (runOne (item T w (Nat.add a k)))) = true := h
    rw [brec] at h'
    split_ifs at h' with h3
    by_cases h4 : i = a + k
    · rw [h4]; exact runOne_ok h3
    · exact run_ok h' i h1 (by omega)

theorem follow_ok {T w N : ℕ} (hN : ∀ i < N, Dead (item T w i)) : ∀ (l : List St) (E : ℕ), follow T w N l E = true → ¬ Good l
  | [], _, _, h => by obtain ⟨t, ht, _⟩ := h; exact List.not_mem_nil ht
  | .bad :: l, E, h, _ => absurd h (by show ¬ (false = true); simp)
  | .mk bl r D n q s :: l, E, h, hg => by
    have h' : (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (follow T w N l (Nat.shiftRight E 64))
          (fits bl r (gather (full D)) q (item T w (Nat.land (Nat.shiftRight E 48) 65535)) (Nat.land E 281474976710655)))
        false (Nat.ble N (Nat.land (Nat.shiftRight E 48) 65535)))
      (follow T w N l E) (paint bl (opens D) r)) = true := h
    rw [brec, brec, brec, ble_e] at h'
    simp only [decide_eq_true_eq] at h'
    obtain ⟨t, ht, hta⟩ := hg
    split_ifs at h' with h1 h2 h3
    · rcases List.mem_cons.mp ht with e | e
      · rw [e] at hta
        obtain ⟨S, hS, hc, hi, hC⟩ := hta
        exact hc (paint_ok hS hi hC h1)
      · exact follow_ok hN l E h' ⟨t, e, hta⟩
    · rcases List.mem_cons.mp ht with e | e
      · rw [e] at hta
        have h4 := hN _ (not_le.mp h2)
        exact h4.2 (fits_ok h3 h4.1 hta)
      · exact follow_ok hN l _ h' ⟨t, e, hta⟩

theorem level_ok {T w N x E : ℕ} (hN : ∀ i < N, Dead (item T w i)) (h : level T w N x E = true) : Dead x := by
  unfold level at h; rw [brec] at h
  split_ifs at h with h1
  refine ⟨h1, fun ha => ?_⟩
  have h' : descend (fun l => follow T w N l E) (sB x) (sR x) (mkD (sB x) (sC x)) (sN x) (sQ x) (sS x) (pick (mkD (sB x) (sC x)) (sN x)) = true := h
  obtain ⟨l, hl, h2⟩ := descend_ok h' ha
  exact follow_ok hN l E h2 hl

theorem exists_label {k : ℕ} (l : Fin k → V) (hl : Function.Injective l) :
    ∃ σ : Equiv.Perm V, ∀ i, (σ (l i)).val = i.val := by
  have hk : k ≤ 12 := by simpa using Fintype.card_le_of_injective l hl
  let g : Fin k → V := Fin.castLE hk
  have hg : Function.Injective g := Fin.castLE_injective hk
  classical
  let e : {a // a ∈ Set.range l} ≃ {a // a ∈ Set.range g} := (Equiv.ofInjective l hl).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (l i) ⟨i, rfl⟩]
  have h1 : (⟨l i, ⟨i, rfl⟩⟩ : {a // a ∈ Set.range l}) = Equiv.ofInjective l hl i := rfl
  show ((Equiv.ofInjective g hg) ((Equiv.ofInjective l hl).symm ⟨l i, ⟨i, rfl⟩⟩)).val.val = _
  rw [h1, Equiv.symm_apply_apply]; rfl

theorem root_ok {x : ℕ} {S K : Finset (Finset V)} (hd : Dead x) (hS : Sys S) (σ : Equiv.Perm V) (hKS : K ⊆ S)
    (hK : ∀ b, mv σ b ∈ (sB x).map pts ↔ b ∈ K)
    (hcl : ∀ b ∈ S, ∀ i ∈ b, (sC x).testBit (σ i).val = true → b ∈ K)
    (hr : S.card = sR x + K.card) (hq : (S.filter (fun b => b.card = 4)).card = sQ x + (K.filter (fun b => b.card = 4)).card) :
    Col S := by
  by_contra hc
  have hU : Uk (mvS σ S) (sB x) = mvS σ (S \ K) := by
    ext b; rw [Uk, mem_filter, mem_mvS, mem_mvS, mem_sdiff, ← hK, Equiv.apply_symm_apply]
  have hf : ∀ T, (mvS σ T).filter (fun b => b.card = 4) = mvS σ (T.filter (fun b => b.card = 4)) := by
    intro T; ext b; rw [mem_filter, mem_mvS, mem_mvS, mem_filter]
    have := card_mv σ ((mv σ).symm b); rw [Equiv.apply_symm_apply] at this; rw [this]
  refine hd.2 (alive_of (S := mvS σ S) (sys_mv hS) (fun hh => hc (col_mv hh)) hd.1 ?_ ?_ ?_ ?_)
  · intro m hm
    have h1 := (hK ((mv σ).symm (pts m))).mp (by rw [Equiv.apply_symm_apply]; exact List.mem_map_of_mem hm)
    exact mem_mvS.mpr (hKS h1)
  · intro b hb i hib hi
    obtain ⟨a, ha, rfl⟩ := exists_mvS hb
    rw [mem_mv] at hib
    have := (hK a).mpr (hcl a ha _ hib (by rw [Equiv.apply_symm_apply]; exact hi))
    obtain ⟨m, hm, h⟩ := List.mem_map.mp this
    exact ⟨m, hm, h⟩
  · rw [hU, mvS, card_map, card_sdiff_of_subset hKS]; omega
  · rw [hU, hf, mvS, card_map]
    have h2 : (S \ K).filter (fun b => b.card = 4) = S.filter (fun b => b.card = 4) \ K.filter (fun b => b.card = 4) := by
      ext b; simp only [mem_filter, mem_sdiff]; tauto
    rw [h2, card_sdiff_of_subset (filter_subset_filter _ hKS)]; omega

theorem mv_of {σ : Equiv.Perm V} {b : Finset V} {m : ℕ} (h : ∀ i, σ i ∈ pts m ↔ i ∈ b) (b' : Finset V) : mv σ b' = pts m ↔ b' = b := by
  have h1 : mv σ b = pts m := by
    ext i; rw [mem_mv, ← h, Equiv.apply_symm_apply]
  rw [← h1, (mv σ).injective.eq_iff]

theorem pts_eq {σ : Equiv.Perm V} {b : Finset V} {m : ℕ} (hc : (pts m).card = b.card) (h : ∀ i ∈ b, σ i ∈ pts m) : ∀ i, σ i ∈ pts m ↔ i ∈ b := by
  have h1 : mv σ b ⊆ pts m := fun i hi => by rw [mem_mv] at hi; have := h _ hi; rwa [Equiv.apply_symm_apply] at this
  have h2 := eq_of_subset_of_card_le h1 (by rw [hc, card_mv])
  intro i; rw [← h2, mem_mv']

theorem exists_label' (l : List V) (h : l.Nodup) : ∃ σ : Equiv.Perm V, ∀ (i : ℕ) (hi : i < l.length), (σ l[i]).val = i := by
  obtain ⟨σ, hσ⟩ := exists_label l.get (List.nodup_iff_injective_get.mp h)
  exact ⟨σ, fun i hi => hσ ⟨i, hi⟩⟩

theorem two_in {b : Finset V} {p : V} (h : b.card = 2) (hp : p ∈ b) : ∃ q, q ≠ p ∧ b = {p, q} := by
  have h1 : (b.erase p).card = 1 := by rw [card_erase_of_mem hp, h]
  obtain ⟨q, hq⟩ := card_eq_one.mp h1
  have h2 : q ∈ b.erase p := by rw [hq]; simp
  exact ⟨q, (mem_erase.mp h2).1, by rw [← insert_erase hp, hq]⟩
theorem three_in {b : Finset V} {p : V} (h : b.card = 3) (hp : p ∈ b) : ∃ q r, q ≠ p ∧ r ≠ p ∧ r ≠ q ∧ b = {p, q, r} := by
  have h1 : (b.erase p).card = 2 := by rw [card_erase_of_mem hp, h]
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (b.erase p).card)
  obtain ⟨r, hr, he⟩ := two_in h1 hq
  have h2 : r ∈ b.erase p := by rw [he]; simp
  exact ⟨q, r, (mem_erase.mp hq).1, (mem_erase.mp h2).1, hr, by rw [← insert_erase hp, he]⟩
theorem four_in {b : Finset V} {p : V} (h : b.card = 4) (hp : p ∈ b) :
    ∃ q r s, q ≠ p ∧ r ≠ p ∧ s ≠ p ∧ r ≠ q ∧ s ≠ q ∧ s ≠ r ∧ b = {p, q, r, s} := by
  have h1 : (b.erase p).card = 3 := by rw [card_erase_of_mem hp, h]
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (b.erase p).card)
  obtain ⟨r, s, hr, hs, hsr, he⟩ := three_in h1 hq
  have h2 : r ∈ b.erase p := by rw [he]; simp
  have h3 : s ∈ b.erase p := by rw [he]; simp
  exact ⟨q, r, s, (mem_erase.mp hq).1, (mem_erase.mp h2).1, (mem_erase.mp h3).1, hr, hs, hsr, by rw [← insert_erase hp, he]⟩
theorem three_in' {b : Finset V} {p q : V} (h : b.card = 3) (hp : p ∈ b) (hq : q ∈ b) (hqp : q ≠ p) :
    ∃ r, r ≠ p ∧ r ≠ q ∧ b = {p, q, r} := by
  have h1 : (b.erase p).card = 2 := by rw [card_erase_of_mem hp, h]
  obtain ⟨r, hr, he⟩ := two_in h1 (mem_erase.mpr ⟨hqp, hq⟩)
  have h2 : r ∈ b.erase p := by rw [he]; simp
  exact ⟨r, (mem_erase.mp h2).1, hr, by rw [← insert_erase hp, he]⟩
theorem four_in' {b : Finset V} {p q : V} (h : b.card = 4) (hp : p ∈ b) (hq : q ∈ b) (hqp : q ≠ p) :
    ∃ r s, r ≠ p ∧ s ≠ p ∧ r ≠ q ∧ s ≠ q ∧ s ≠ r ∧ b = {p, q, r, s} := by
  have h1 : (b.erase p).card = 3 := by rw [card_erase_of_mem hp, h]
  obtain ⟨r, s, hr, hs, hsr, he⟩ := three_in h1 (mem_erase.mpr ⟨hqp, hq⟩)
  have h2 : r ∈ b.erase p := by rw [he]; simp
  have h3 : s ∈ b.erase p := by rw [he]; simp
  exact ⟨r, s, (mem_erase.mp h2).1, (mem_erase.mp h3).1, hr, hs, hsr, by rw [← insert_erase hp, he]⟩

theorem sig_eq {σ : Equiv.Perm V} {i p : V} {n : ℕ} (h : (σ p).val = n) (hi : (σ i).val = n) : i = p :=
  σ.injective (Fin.ext (hi.trans h.symm))
theorem tb3 {n : ℕ} (h : (3 : ℕ).testBit n = true) : n = 0 ∨ n = 1 := by
  have := Nat.testBit_two_pow_sub_one 2 n
  rw [show (2 ^ 2 - 1 : ℕ) = 3 by norm_num, h] at this
  have := of_decide_eq_true this.symm; omega
theorem in_pts {σ : Equiv.Perm V} {p : V} {m n : ℕ} (h : (σ p).val = n) (hm : m.testBit n = true) : σ p ∈ pts m := by
  rw [mem_pts, h]; exact hm

def P2a : ℕ := 0x3c003b0606
def P2b : ℕ := 0xe003b0814
def P2c : ℕ := 0x1e003b0905

theorem peel_ok (ha : Dead P2a) (hb : Dead P2b) (hc : Dead P2c) {S : Finset (Finset V)} (hS : Sys S) (h12 : S.card = 12)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {x v : V} (hxv : v ≠ x) (hx : ∀ b ∈ S, x ∉ b)
    (hv : (S.filter (fun b => v ∈ b)).card ≤ 1) : Col S := by
  rcases Nat.eq_zero_or_pos (S.filter (fun b => v ∈ b)).card with h0 | h0
  · have hv0 : ∀ b ∈ S, v ∉ b := fun b hb hvb => by
      have h1 : b ∈ S.filter (fun b => v ∈ b) := mem_filter.mpr ⟨hb, hvb⟩
      have := card_pos.mpr ⟨b, h1⟩; omega
    obtain ⟨Q, hQ⟩ := card_eq_one.mp hq
    have hQ1 : Q ∈ S.filter (fun b => b.card = 4) := by rw [hQ]; simp
    obtain ⟨hQS, hQ4⟩ := mem_filter.mp hQ1
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨q, r, s, e1, e2, e3, e4, e5, e6, he⟩ := four_in hQ4 hp
    have hxQ := hx Q hQS
    have hvQ := hv0 Q hQS
    rw [he] at hxQ hvQ
    simp only [mem_insert, mem_singleton, not_or] at hxQ hvQ
    obtain ⟨σ, hσ⟩ := exists_label' [x, v, p, q, r, s] (by simp [Ne.symm hxv, hxQ, hvQ, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm])
    have s0 := hσ 0 (by simp); have s1 := hσ 1 (by simp); have s2 := hσ 2 (by simp)
    have s3 := hσ 3 (by simp); have s4 := hσ 4 (by simp); have s5 := hσ 5 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4 s5
    have hQp := pts_eq (σ := σ) (b := Q) (m := 60) (by rw [hQ4]; decide +kernel) (by
      intro i hi; rw [he] at hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact in_pts s2 (by decide)
      · exact in_pts s3 (by decide)
      · exact in_pts s4 (by decide)
      · exact in_pts s5 (by decide))
    refine root_ok (K := {Q}) ha hS σ (by simpa using hQS) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
    · rw [show sB P2a = [60] by decide +kernel]; simp only [List.map_cons, List.map_nil, List.mem_singleton, mem_singleton]
      exact mv_of hQp b
    · rw [show sC P2a = 3 by decide +kernel] at h
      rcases tb3 h with h | h
      · exact absurd (sig_eq s0 h ▸ hi) (hx b hb)
      · exact absurd (sig_eq s1 h ▸ hi) (hv0 b hb)
    · rw [h12, card_singleton]; decide +kernel
    · rw [hq, filter_singleton, if_pos hQ4, card_singleton]; decide +kernel
  · obtain ⟨B, hB⟩ := card_eq_one.mp (le_antisymm hv h0)
    have hB1 : B ∈ S.filter (fun b => v ∈ b) := by rw [hB]; simp
    obtain ⟨hBS, hvB⟩ := mem_filter.mp hB1
    have hv1 : ∀ b ∈ S, v ∈ b → b = B := fun b hb hvb => by
      have : b ∈ S.filter (fun b => v ∈ b) := mem_filter.mpr ⟨hb, hvb⟩
      rw [hB] at this; exact mem_singleton.mp this
    have hxB := hx B hBS
    rcases hS.card B hBS with h3 | h4
    · obtain ⟨p, q, e1, e2, e3, he⟩ := three_in h3 hvB
      rw [he] at hxB
      simp only [mem_insert, mem_singleton, not_or] at hxB
      obtain ⟨σ, hσ⟩ := exists_label' [x, v, p, q] (by simp [hxB, e1.symm, e2.symm, e3.symm])
      have s0 := hσ 0 (by simp); have s1 := hσ 1 (by simp); have s2 := hσ 2 (by simp); have s3 := hσ 3 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3
      have hBp := pts_eq (σ := σ) (b := B) (m := 14) (by rw [h3]; decide +kernel) (by
        intro i hi; rw [he] at hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact in_pts s1 (by decide)
        · exact in_pts s2 (by decide)
        · exact in_pts s3 (by decide))
      refine root_ok (K := {B}) hb hS σ (by simpa using hBS) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
      · rw [show sB P2b = [14] by decide +kernel]; simp only [List.map_cons, List.map_nil, List.mem_singleton, mem_singleton]
        exact mv_of hBp b
      · rw [show sC P2b = 3 by decide +kernel] at h
        rcases tb3 h with h | h
        · exact absurd (sig_eq s0 h ▸ hi) (hx b hb)
        · exact mem_singleton.mpr (hv1 b hb (sig_eq s1 h ▸ hi))
      · rw [h12, card_singleton]; decide +kernel
      · rw [hq, filter_singleton, if_neg (by omega), card_empty]; decide +kernel
    · obtain ⟨p, q, r, e1, e2, e3, e4, e5, e6, he⟩ := four_in h4 hvB
      rw [he] at hxB
      simp only [mem_insert, mem_singleton, not_or] at hxB
      obtain ⟨σ, hσ⟩ := exists_label' [x, v, p, q, r] (by simp [hxB, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm])
      have s0 := hσ 0 (by simp); have s1 := hσ 1 (by simp); have s2 := hσ 2 (by simp); have s3 := hσ 3 (by simp)
      have s4 := hσ 4 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4
      have hBp := pts_eq (σ := σ) (b := B) (m := 30) (by rw [h4]; decide +kernel) (by
        intro i hi; rw [he] at hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact in_pts s1 (by decide)
        · exact in_pts s2 (by decide)
        · exact in_pts s3 (by decide)
        · exact in_pts s4 (by decide))
      refine root_ok (K := {B}) hc hS σ (by simpa using hBS) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
      · rw [show sB P2c = [30] by decide +kernel]; simp only [List.map_cons, List.map_nil, List.mem_singleton, mem_singleton]
        exact mv_of hBp b
      · rw [show sC P2c = 3 by decide +kernel] at h
        rcases tb3 h with h | h
        · exact absurd (sig_eq s0 h ▸ hi) (hx b hb)
        · exact mem_singleton.mpr (hv1 b hb (sig_eq s1 h ▸ hi))
      · rw [h12, card_singleton]; decide +kernel
      · rw [hq, filter_singleton, if_pos h4, card_singleton]; decide +kernel

theorem Sys.mono {S T : Finset (Finset V)} (h : Sys S) (hT : T ⊆ S) : Sys T :=
  ⟨fun b hb => h.card b (hT hb), fun b hb b' hb' => h.lin b (hT hb) b' (hT hb'),
    (card_le_card (filter_subset_filter _ hT)).trans h.quad⟩

/-- A point `v` of the block `T` through a point `x` of degree one cannot have degree at most two. -/
theorem P2_ok (ha : Dead P2a) (hb : Dead P2b) (hc : Dead P2c) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) (h5 : ∀ w, (S.filter (fun b => w ∈ b)).card ≤ 5)
    {T : Finset V} (hT : T ∈ S) (hT3 : T.card = 3) {x v : V} (hxT : x ∈ T) (hvT : v ∈ T) (hvx : v ≠ x)
    (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : (S.filter (fun b => v ∈ b)).card ≤ 2) : Col S := by
  obtain ⟨w, hwx, hwv, he⟩ := three_in' hT3 hxT hvT hvx
  have hwT : w ∈ T := by rw [he]; simp
  have hfe : ∀ u ∈ T, ((S.erase T).filter (fun b => u ∈ b)).card = (S.filter (fun b => u ∈ b)).card - 1 := fun u hu => by
    rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hT, hu⟩)]
  obtain ⟨c, c1, c2⟩ := peel_ok ha hb hc (hS.mono (erase_subset T S)) (by rw [card_erase_of_mem hT, h13])
    (by rw [filter_erase, erase_eq_of_notMem (fun h => by have := (mem_filter.mp h).2; omega)]; exact hq) hvx
    (fun b hb hxb => (mem_erase.mp hb).1 (hx b (mem_erase.mp hb).2 hxb)) (by rw [hfe v hvT]; omega)
  let N := (S.erase T).filter (fun b => v ∈ b) ∪ (S.erase T).filter (fun b => w ∈ b)
  have hN : (N.image c).card ≤ 5 := by
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [hfe v hvT, hfe w hwT]; have := h5 w; omega
  obtain ⟨t, ht, htN⟩ : ∃ t ∈ range 6, t ∉ N.image c := by
    by_contra hh; push Not at hh
    have := card_le_card (show range 6 ⊆ N.image c from hh); rw [card_range] at this; omega
  have key : ∀ b ∈ S, b ≠ T → c b = t → Disjoint b T := by
    intro b hb hbT hbt
    have hbe : b ∈ S.erase T := mem_erase.mpr ⟨hbT, hb⟩
    rw [Finset.disjoint_left]; intro i hi hiT
    rw [he] at hiT; simp only [mem_insert, mem_singleton] at hiT
    rcases hiT with rfl | rfl | rfl
    · exact hbT (hx b hb hi)
    · exact htN (mem_image.mpr ⟨b, mem_union_left _ (mem_filter.mpr ⟨hbe, hi⟩), hbt⟩)
    · exact htN (mem_image.mpr ⟨b, mem_union_right _ (mem_filter.mpr ⟨hbe, hi⟩), hbt⟩)
  refine ⟨fun b => if b = T then t else c b, fun b hb => ?_, fun b hb b' hb' hne h => ?_⟩
  · by_cases h : b = T
    · simp only [h, if_true]; exact mem_range.mp ht
    · simp only [h, if_false]; exact c1 b (mem_erase.mpr ⟨h, hb⟩)
  · by_cases h1 : b = T <;> by_cases h2 : b' = T
    · exact absurd (h1.trans h2.symm) hne
    · simp only [h1, h2, if_true, if_false] at h; rw [h1]; exact (key b' hb' h2 h.symm).symm
    · simp only [h1, h2, if_true, if_false] at h; rw [h2]; exact key b hb h1 h
    · simp only [h1, h2, if_false] at h
      exact c2 b (mem_erase.mpr ⟨h1, hb⟩) b' (mem_erase.mpr ⟨h2, hb'⟩) hne h

def G1a : ℕ := 0x1600d003b0715
theorem g1a_ok (hd : Dead G1a) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) (hTB : T ≠ B)
    {x v c w u : V} (hnd : [x, v, c, w, u].Nodup) (hT3 : T.card = 3) (hB3 : B.card = 3)
    (heT : T = {x, c, w}) (heB : B = {v, c, u}) (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  obtain ⟨σ, hσ⟩ := exists_label' _ hnd
  have s0 := hσ 0 (by simp)
  have s1 := hσ 1 (by simp)
  have s2 := hσ 2 (by simp)
  have s3 := hσ 3 (by simp)
  have s4 := hσ 4 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4
  have hTp := pts_eq (σ := σ) (b := T) (m := 13) (by rw [hT3]; decide +kernel) (by
    intro i hi; rw [heT] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s0 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s3 (by decide))
  have hBp := pts_eq (σ := σ) (b := B) (m := 22) (by rw [hB3]; decide +kernel) (by
    intro i hi; rw [heB] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s1 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s4 (by decide))
  refine root_ok (K := {T, B}) hd hS σ (by
      intro b hb; rcases mem_insert.mp hb with h | h
      · rw [h]; exact hT
      · rw [mem_singleton.mp h]; exact hB) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
  · rw [show sB G1a = [13, 22] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    rw [mv_of hTp b, mv_of hBp b]
  · rw [show sC G1a = 3 by decide +kernel] at h
    rcases tb3 h with h | h
    · exact mem_insert.mpr (Or.inl (hx b hb (sig_eq s0 h ▸ hi)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hv b hb (sig_eq s1 h ▸ hi))))
  · rw [h13, card_pair hTB]; decide +kernel
  · rw [hq, filter_insert, if_neg (by omega), filter_singleton, if_neg (by omega), card_empty]; decide +kernel

def G1b : ℕ := 0x3200d003b0716
theorem g1b_ok (hd : Dead G1b) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) (hTB : T ≠ B)
    {x v a b c d : V} (hnd : [x, v, a, b, c, d].Nodup) (hT3 : T.card = 3) (hB3 : B.card = 3)
    (heT : T = {x, a, b}) (heB : B = {v, c, d}) (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  obtain ⟨σ, hσ⟩ := exists_label' _ hnd
  have s0 := hσ 0 (by simp)
  have s1 := hσ 1 (by simp)
  have s2 := hσ 2 (by simp)
  have s3 := hσ 3 (by simp)
  have s4 := hσ 4 (by simp)
  have s5 := hσ 5 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4 s5
  have hTp := pts_eq (σ := σ) (b := T) (m := 13) (by rw [hT3]; decide +kernel) (by
    intro i hi; rw [heT] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s0 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s3 (by decide))
  have hBp := pts_eq (σ := σ) (b := B) (m := 50) (by rw [hB3]; decide +kernel) (by
    intro i hi; rw [heB] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s1 (by decide)
    · exact in_pts s4 (by decide)
    · exact in_pts s5 (by decide))
  refine root_ok (K := {T, B}) hd hS σ (by
      intro b hb; rcases mem_insert.mp hb with h | h
      · rw [h]; exact hT
      · rw [mem_singleton.mp h]; exact hB) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
  · rw [show sB G1b = [13, 50] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    rw [mv_of hTp b, mv_of hBp b]
  · rw [show sC G1b = 3 by decide +kernel] at h
    rcases tb3 h with h | h
    · exact mem_insert.mpr (Or.inl (hx b hb (sig_eq s0 h ▸ hi)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hv b hb (sig_eq s1 h ▸ hi))))
  · rw [h13, card_pair hTB]; decide +kernel
  · rw [hq, filter_insert, if_neg (by omega), filter_singleton, if_neg (by omega), card_empty]; decide +kernel

def G3a : ℕ := 0x3600d003b0806
theorem g3a_ok (hd : Dead G3a) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) (hTB : T ≠ B)
    {x v c w u s : V} (hnd : [x, v, c, w, u, s].Nodup) (hT3 : T.card = 3) (hB3 : B.card = 4)
    (heT : T = {x, c, w}) (heB : B = {v, c, u, s}) (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  obtain ⟨σ, hσ⟩ := exists_label' _ hnd
  have s0 := hσ 0 (by simp)
  have s1 := hσ 1 (by simp)
  have s2 := hσ 2 (by simp)
  have s3 := hσ 3 (by simp)
  have s4 := hσ 4 (by simp)
  have s5 := hσ 5 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4 s5
  have hTp := pts_eq (σ := σ) (b := T) (m := 13) (by rw [hT3]; decide +kernel) (by
    intro i hi; rw [heT] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s0 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s3 (by decide))
  have hBp := pts_eq (σ := σ) (b := B) (m := 54) (by rw [hB3]; decide +kernel) (by
    intro i hi; rw [heB] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact in_pts s1 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s4 (by decide)
    · exact in_pts s5 (by decide))
  refine root_ok (K := {T, B}) hd hS σ (by
      intro b hb; rcases mem_insert.mp hb with h | h
      · rw [h]; exact hT
      · rw [mem_singleton.mp h]; exact hB) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
  · rw [show sB G3a = [13, 54] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    rw [mv_of hTp b, mv_of hBp b]
  · rw [show sC G3a = 3 by decide +kernel] at h
    rcases tb3 h with h | h
    · exact mem_insert.mpr (Or.inl (hx b hb (sig_eq s0 h ▸ hi)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hv b hb (sig_eq s1 h ▸ hi))))
  · rw [h13, card_pair hTB]; decide +kernel
  · rw [hq, filter_insert, if_neg (by omega), filter_singleton, if_pos hB3, card_singleton]; decide +kernel

def G3b : ℕ := 0x7200d003b0807
theorem g3b_ok (hd : Dead G3b) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) (hTB : T ≠ B)
    {x v a b c d e : V} (hnd : [x, v, a, b, c, d, e].Nodup) (hT3 : T.card = 3) (hB3 : B.card = 4)
    (heT : T = {x, a, b}) (heB : B = {v, c, d, e}) (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  obtain ⟨σ, hσ⟩ := exists_label' _ hnd
  have s0 := hσ 0 (by simp)
  have s1 := hσ 1 (by simp)
  have s2 := hσ 2 (by simp)
  have s3 := hσ 3 (by simp)
  have s4 := hσ 4 (by simp)
  have s5 := hσ 5 (by simp)
  have s6 := hσ 6 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3 s4 s5 s6
  have hTp := pts_eq (σ := σ) (b := T) (m := 13) (by rw [hT3]; decide +kernel) (by
    intro i hi; rw [heT] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s0 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s3 (by decide))
  have hBp := pts_eq (σ := σ) (b := B) (m := 114) (by rw [hB3]; decide +kernel) (by
    intro i hi; rw [heB] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact in_pts s1 (by decide)
    · exact in_pts s4 (by decide)
    · exact in_pts s5 (by decide)
    · exact in_pts s6 (by decide))
  refine root_ok (K := {T, B}) hd hS σ (by
      intro b hb; rcases mem_insert.mp hb with h | h
      · rw [h]; exact hT
      · rw [mem_singleton.mp h]; exact hB) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
  · rw [show sB G3b = [13, 114] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    rw [mv_of hTp b, mv_of hBp b]
  · rw [show sC G3b = 3 by decide +kernel] at h
    rcases tb3 h with h | h
    · exact mem_insert.mpr (Or.inl (hx b hb (sig_eq s0 h ▸ hi)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hv b hb (sig_eq s1 h ▸ hi))))
  · rw [h13, card_pair hTB]; decide +kernel
  · rw [hq, filter_insert, if_neg (by omega), filter_singleton, if_pos hB3, card_singleton]; decide +kernel


/-- A point outside `T` lies on more than one block, for a three-point block through it. -/
theorem G1_ok (h1 : Dead G1a) (h2 : Dead G1b) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) {x v : V} (hxT : x ∈ T)
    (hvT : v ∉ T) (hvB : v ∈ B) (hT3 : T.card = 3) (hB3 : B.card = 3) (hx : ∀ b ∈ S, x ∈ b → b = T)
    (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  have hTB : T ≠ B := fun h => hvT (h ▸ hvB)
  have hxB : x ∉ B := fun h => hTB (hx B hB h).symm
  by_cases hc : ∃ c, c ∈ T ∧ c ∈ B
  · obtain ⟨c, hcT, hcB⟩ := hc
    have hcx : c ≠ x := fun h => hxB (h ▸ hcB)
    have hcv : c ≠ v := fun h => hvT (h ▸ hcT)
    obtain ⟨w, w1, w2, heT⟩ := three_in' hT3 hxT hcT hcx
    obtain ⟨u, u1, u2, heB⟩ := three_in' hB3 hvB hcB hcv
    have hwB : w ∉ B := fun h => hTB (hS.lin T hT B hB c w w2.symm hcT (by rw [heT]; simp) hcB h)
    rw [heT] at hvT; rw [heB] at hxB hwB
    simp only [mem_insert, mem_singleton, not_or] at hvT hxB hwB
    refine g1a_ok (x := x) (v := v) (c := c) (w := w) (u := u) h1 hS h13 hq hT hB hTB ?_ hT3 hB3 heT heB hx hv
    simp [hxB, hcv.symm, hvT, hwB, w1.symm, w2.symm, u1.symm, u2.symm]
  · obtain ⟨a, b, a1, a2, a3, heT⟩ := three_in hT3 hxT
    obtain ⟨c, d, c1, c2, c3, heB⟩ := three_in hB3 hvB
    have hd : ∀ i ∈ T, i ∉ B := fun i hi hi' => hc ⟨i, hi, hi'⟩
    have n1 := hd a (by rw [heT]; simp); have n2 := hd b (by rw [heT]; simp)
    rw [heT] at hvT; rw [heB] at hxB n1 n2
    simp only [mem_insert, mem_singleton, not_or] at hvT hxB n1 n2
    refine g1b_ok (x := x) (v := v) (a := a) (b := b) (c := c) (d := d) h2 hS h13 hq hT hB hTB ?_ hT3 hB3 heT heB hx hv
    simp [hxB, hvT, n1, n2, a1.symm, a2.symm, a3.symm, c1.symm, c2.symm, c3.symm]

/-- The same for a point whose only block has four points. -/
theorem G3_ok (h1 : Dead G3a) (h2 : Dead G3b) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T B : Finset V} (hT : T ∈ S) (hB : B ∈ S) {x v : V} (hxT : x ∈ T)
    (hvT : v ∉ T) (hvB : v ∈ B) (hT3 : T.card = 3) (hB3 : B.card = 4) (hx : ∀ b ∈ S, x ∈ b → b = T)
    (hv : ∀ b ∈ S, v ∈ b → b = B) : Col S := by
  have hTB : T ≠ B := fun h => hvT (h ▸ hvB)
  have hxB : x ∉ B := fun h => hTB (hx B hB h).symm
  by_cases hc : ∃ c, c ∈ T ∧ c ∈ B
  · obtain ⟨c, hcT, hcB⟩ := hc
    have hcx : c ≠ x := fun h => hxB (h ▸ hcB)
    have hcv : c ≠ v := fun h => hvT (h ▸ hcT)
    obtain ⟨w, w1, w2, heT⟩ := three_in' hT3 hxT hcT hcx
    obtain ⟨u, s, u1, u2, u3, u4, u5, heB⟩ := four_in' hB3 hvB hcB hcv
    have hwB : w ∉ B := fun h => hTB (hS.lin T hT B hB c w w2.symm hcT (by rw [heT]; simp) hcB h)
    rw [heT] at hvT; rw [heB] at hxB hwB
    simp only [mem_insert, mem_singleton, not_or] at hvT hxB hwB
    refine g3a_ok (x := x) (v := v) (c := c) (w := w) (u := u) (s := s) h1 hS h13 hq hT hB hTB ?_ hT3 hB3 heT heB hx hv
    simp [hxB, hcv.symm, hvT, hwB, w1.symm, w2.symm, u1.symm, u2.symm, u3.symm, u4.symm, u5.symm]
  · obtain ⟨a, b, a1, a2, a3, heT⟩ := three_in hT3 hxT
    obtain ⟨c, d, e, c1, c2, c3, c4, c5, c6, heB⟩ := four_in hB3 hvB
    have hd : ∀ i ∈ T, i ∉ B := fun i hi hi' => hc ⟨i, hi, hi'⟩
    have n1 := hd a (by rw [heT]; simp); have n2 := hd b (by rw [heT]; simp)
    rw [heT] at hvT; rw [heB] at hxB n1 n2
    simp only [mem_insert, mem_singleton, not_or] at hvT hxB n1 n2
    refine g3b_ok (x := x) (v := v) (a := a) (b := b) (c := c) (d := d) (e := e) h2 hS h13 hq hT hB hTB ?_ hT3 hB3 heT heB hx hv
    simp [hxB, hvT, n1, n2, a1.symm, a2.symm, a3.symm, c1.symm, c2.symm, c3.symm, c4.symm, c5.symm, c6.symm]

def G0 : ℕ := 0xd003c0514
/-- Every point lies on some block. -/
theorem G0_ok (hd : Dead G0) {S : Finset (Finset V)} (hS : Sys S) (h13 : S.card = 13)
    (hq : (S.filter (fun b => b.card = 4)).card = 1) {T : Finset V} (hT : T ∈ S) (hT3 : T.card = 3) {x v : V}
    (hxT : x ∈ T) (hvT : v ∉ T) (hx : ∀ b ∈ S, x ∈ b → b = T) (hv : ∀ b ∈ S, v ∉ b) : Col S := by
  obtain ⟨p, q, e1, e2, e3, he⟩ := three_in hT3 hxT
  rw [he] at hvT
  simp only [mem_insert, mem_singleton, not_or] at hvT
  obtain ⟨σ, hσ⟩ := exists_label' [x, v, p, q] (by simp [hvT, Ne.symm hvT.1, e1.symm, e2.symm, e3.symm])
  have s0 := hσ 0 (by simp); have s1 := hσ 1 (by simp); have s2 := hσ 2 (by simp); have s3 := hσ 3 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at s0 s1 s2 s3
  have hTp := pts_eq (σ := σ) (b := T) (m := 13) (by rw [hT3]; decide +kernel) (by
    intro i hi; rw [he] at hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact in_pts s0 (by decide)
    · exact in_pts s2 (by decide)
    · exact in_pts s3 (by decide))
  refine root_ok (K := {T}) hd hS σ (by simpa using hT) (fun b => ?_) (fun b hb i hi h => ?_) ?_ ?_
  · rw [show sB G0 = [13] by decide +kernel]; simp only [List.map_cons, List.map_nil, List.mem_singleton, mem_singleton]
    exact mv_of hTp b
  · rw [show sC G0 = 3 by decide +kernel] at h
    rcases tb3 h with h | h
    · exact mem_singleton.mpr (hx b hb (sig_eq s0 h ▸ hi))
    · exact absurd (sig_eq s1 h ▸ hi) (hv b hb)
  · rw [h13, card_singleton]; decide +kernel
  · rw [hq, filter_singleton, if_neg (by omega), card_empty]; decide +kernel

def T1_p2a : ℕ := 0xe209088818428148060c0003081811261509040a00000006202d0b0a0208000000000036019b0006
def T2_p2a : ℕ := 0xd08a208448123041421309815060c000c808214242a81811300e26040c000c0188468050c4422054346040c00000014111807204c0152d07020a0000005802902061140c50ac7020b000000b005412031240851197020c00000088484130505402340d7020c0000008814844412c20981e07020c0000000002a01850c20230998000a0000000004813840920450ac8000b0000000008056410c20291518000c0000000009404c007004e2458000c
private def R0_p2a : {_u : Unit // run T2_p2a 116 0 10 = true} := ⟨(), by decide +kernel⟩
private def R1_p2a : {_u : Unit // run T2_p2a 116 10 2 = true} := ⟨(), by decide +kernel⟩
theorem dead2_p2a : ∀ i < 12, Dead (item T2_p2a 116 i) := by
  intro i hi
  by_cases h0 : i < 10
  · exact run_ok R0_p2a.2 i (by omega) (by omega)
  exact run_ok R1_p2a.2 i (by omega) (by omega)
private def L1_0_p2a : {_u : Unit // level T2_p2a 116 12 (item T1_p2a 80 0) 0x548b7a129360 = true} := ⟨(), by decide +kernel⟩
private def L1_1_p2a : {_u : Unit // level T2_p2a 116 12 (item T1_p2a 80 1) 0x434b2506891a70003ba96450328170002b41a362589070002b41a30258967000153b28764a910 = true} := ⟨(), by decide +kernel⟩
private def L1_2_p2a : {_u : Unit // level T2_p2a 116 12 (item T1_p2a 80 2) 0xa4207b136895a00067158b4632a09000a4287b136095a0007b1a74305862900057410b39a58260007b1874305a629000617985463ba020002b647a3851920000a42b78136a9500007b147a3059628000916720534b8a90008ba06375981420007b1879305a62400051562739a480b0003ba1794236805000a4287a136095b0007b1a793058624000916b2053478a90008ba86375901420007b197a305462800051572439ab8060003ba97642358010006175894632a0b0007b1478305962a000574b0139a68250002b6a7438509210007b1978305462a00051572639ab8040003ba97142358060006712894635a0b0002b6470385192a000515b2639a78040003ba57142398060002b6074385a92100017150b8a43962 = true} := ⟨(), by decide +kernel⟩
private def L1_3_p2a : {_u : Unit // level T2_p2a 116 12 (item T1_p2a 80 3) 0xb8a3215b79046000a539a0471268b000b8a3214b79056000a53904271b6a80009a3807125b469000a53904a71b628000a5398ba714620000479102365b84a000b8a3512b74096000a539a407126b80009a381702564b9000b8a3412b75096000a53942b71860a000a53940a71862b000a53980a71462b00047913206548ba000b8a3914b72056000a539b427106a8000b8a3915b72046000a5394b27186a0000a539b4a710628000a5394ba7186200009a38b712504690004791b2365084a000b8a3519b74026000a5394027186ab000b8a3419b75026000a5394207186ba000a539a4b7126080009a3817b256409000a539ab4712680000479132b65480a000a5390a471b6820009a3801725b496000a5398ab714602000479103265b8a4000a5394a07186b2000a5398a07146b200047913026548ab0009a38b17250496000a5394ab718602000a539ba47106820004791b326508a4000a5390a871b642000479120365a84b000a539ba8710642000479123065a8b4000479103a65b824000479130a65482b00047910a365b84200006135782940ba = true} := ⟨(), by decide +kernel⟩
theorem dead1_p2a : ∀ i < 4, Dead (item T1_p2a 80 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_p2a L1_0_p2a.2
  · exact level_ok dead2_p2a L1_1_p2a.2
  · exact level_ok dead2_p2a L1_2_p2a.2
  · exact level_ok dead2_p2a L1_3_p2a.2
private def L0_0_p2a : {_u : Unit // level T1_p2a 80 4 P2a 0x3618370a95b240002ba93705128640001ba98160235470000ba9876152403 = true} := ⟨(), by decide +kernel⟩
theorem dead_p2a : Dead P2a := level_ok dead1_p2a L0_0_p2a.2
def T1_p2b : ℕ := 0x55038032a03070000001540e0043068905090006805404304074888070ba026103012442282827081c00028810a06800d0198061a0000000c402501604c90418000000000029015013a021600000000000000700bb0014
def T2_p2b : ℕ := 0x8424a240521200e5037030c00000000000022420913006a0a98010a00000000000043039024401321c8010b000000d40a088828300c40688456050c00000000060854018a12104c1197030b000000c18a2090288412804a8496050c0000000002922412280340193507030a0000000004602421c802c00b4587030b000000000c802820990450231c17030c0000000000001240c409101e2348010a00000000040c24212608a0854167030b00000000000019014312808a116801090000000008034481410d20263427030c0000000000003082a42410312628010a0000000000004642281a00162258010b000b0080a4822421c012310c5125070c000c0882440518411804e02928c5070c0000006804303201900e20850a96050b0000009405104603081260291b06050c000000a484424091440d000e0e86050c0000004882482031290c101a01d6050b00000081241124423011c0070b46050c00000000040624218a1440231137030b000000c207004c040b0a8058c0c6050c000000000e008194811050619037030c00000000049421214413005103c7030b00000000080c4424091880782497030c0000000000004a42281210702a28010b8c08126404112301901430540784080cd018124902111140700430250994080c88420512111406404301900ec054071c00081143030221811405202e4925060ca109406044c03012a02480512464071c000830444411118094052007a145051c0008a042230222412808e0310725060c5104243201841481030a20299304071c000a0142441129418102300d0475060c000c0154049042440a18806960c5060c00098084480a5402500c80438705051c000c20a089028418143201099c05051c000000d048304221280a40613216040c0008a050448143022416002942a5051c0000008424b04442c01600510696040c000000c08a209108818060928586031c000000c10a206403802122052386031c0000000008184123100910348d07011c0004883282810d008604c01a8895060c000000c044a041140a324032c606040c000000000a0856008904a03805c7020c00050928821119004c03401a8385060c0004484112502090c10620071615051b0000008a085280941824818890c6040c000c80a4090180a7001841189225051c0000006045014224181140524b06031b000000c0414811408c02900720e6031c0000000004c01440b00520496507011b00000083245034006804600b4c26040c00088150242120310909a0628075060c0000004c04301851600a80232a26040b000000a202141d00a10620384316040c0000000004843282c01900a22917020b0008066012241050a308c0198455060c000c20a029048c07801601099125060c0000003022842502091450832316040a00000049040a1811580e008c2896040b000000a118444093400c10520636040c00000000038024221120c0d42257020a0000009018604481500930452616040c000e004302822282111180d0a145051c0000007004052211441030911296031b000c02a08940811700490445c285060c00000040c2422181160c800b0aa6040b000c40a102c01340920580464515060c0005041481221110a10640383a05051b000d0084281480908506400ea245051c0000003802600c40a10980340aa6031a000c80a0192081870045040cc425051c000000e009018488304110d4a126040c00000051040922121218105101d6031b0000004424142111c00580328546031c00000000030412808506400e1167011a000a0850240c10904602a01328a5051c0000006044822e020a0460133036040b000a808506202482141410c42435051c0000001c00b008a0850260132c26031a000000c028906014140510385306031c000000d02a104444110980524386040c0000000006403181c004a0452647020b000000c14a808604a02281218236040c00000050241430815003101a1b06031b000000a804812211a00c801508b6031c00000000030219012110c0383607011a000000d006104c04091841425216031c00000000088286860210a013c067020c0000000005204500e004c0436417011b0000000008846041140290074457011c000000c0498085082a520340b016040c0000000005802051440d208c2a47020b0000009808244842d00a80460876040c0000004211820a40890680323a06031b000000882602510444428032c036031c0000000001881050a404a01c24c7011a000000c04a2194080a2840078946040c00000000030218812409600b1627020a00000098168044440324103140d6040c0000000002c02091230a80850d17020a000000c112902281180c805203c6040c00000041840521114802900e2896031b0000000000d00a1062049015143701190000000005804032980a10510877020b000000000d04a20881244218a127020c00000000000032110c0940070558000a0000000004c432024106202c0787020b000000a046024503802600452496031c00000000031024422810a0492987011a00000000091080a6140490380d87020c00000000058020a0c20a10262927011b0000000006042a021a1880d02c17020b0000000000000c80920850711988000900000000060454042132018a5117020b000000c805204422481c00454706031c0000000001440a805104a01c2497011a0000000008a06082842120d13827020c00000000000024118c02500b0178000a00000000081442c1811501063447020c00000000042234018205204524a7011b00000000000027014208600b4468000b000000000e003022110940582b07011c0000000009404413022c80641527020c0000000000002141301030d111a8000a0000000000003801180d00173308000a0000000009104112501210960397020c0000000006085024a04050194587011b0000000000005082480700471c88000b000000000a0482150109100b8457011c0000000008284242a01210624347001c
private def R0_p2b : {_u : Unit // run T2_p2b 128 0 9 = true} := ⟨(), by decide +kernel⟩
private def R1_p2b : {_u : Unit // run T2_p2b 128 9 7 = true} := ⟨(), by decide +kernel⟩
private def R2_p2b : {_u : Unit // run T2_p2b 128 16 7 = true} := ⟨(), by decide +kernel⟩
private def R3_p2b : {_u : Unit // run T2_p2b 128 23 6 = true} := ⟨(), by decide +kernel⟩
private def R4_p2b : {_u : Unit // run T2_p2b 128 29 5 = true} := ⟨(), by decide +kernel⟩
private def R5_p2b : {_u : Unit // run T2_p2b 128 34 3 = true} := ⟨(), by decide +kernel⟩
private def R6_p2b : {_u : Unit // run T2_p2b 128 37 4 = true} := ⟨(), by decide +kernel⟩
private def R7_p2b : {_u : Unit // run T2_p2b 128 41 3 = true} := ⟨(), by decide +kernel⟩
private def R8_p2b : {_u : Unit // run T2_p2b 128 44 3 = true} := ⟨(), by decide +kernel⟩
private def R9_p2b : {_u : Unit // run T2_p2b 128 47 4 = true} := ⟨(), by decide +kernel⟩
private def R10_p2b : {_u : Unit // run T2_p2b 128 51 2 = true} := ⟨(), by decide +kernel⟩
private def R11_p2b : {_u : Unit // run T2_p2b 128 53 2 = true} := ⟨(), by decide +kernel⟩
private def R12_p2b : {_u : Unit // run T2_p2b 128 55 3 = true} := ⟨(), by decide +kernel⟩
private def R13_p2b : {_u : Unit // run T2_p2b 128 58 2 = true} := ⟨(), by decide +kernel⟩
private def R14_p2b : {_u : Unit // run T2_p2b 128 60 2 = true} := ⟨(), by decide +kernel⟩
private def R15_p2b : {_u : Unit // run T2_p2b 128 62 1 = true} := ⟨(), by decide +kernel⟩
private def R16_p2b : {_u : Unit // run T2_p2b 128 63 3 = true} := ⟨(), by decide +kernel⟩
private def R17_p2b : {_u : Unit // run T2_p2b 128 66 2 = true} := ⟨(), by decide +kernel⟩
private def R18_p2b : {_u : Unit // run T2_p2b 128 68 4 = true} := ⟨(), by decide +kernel⟩
private def R19_p2b : {_u : Unit // run T2_p2b 128 72 3 = true} := ⟨(), by decide +kernel⟩
private def R20_p2b : {_u : Unit // run T2_p2b 128 75 5 = true} := ⟨(), by decide +kernel⟩
private def R21_p2b : {_u : Unit // run T2_p2b 128 80 2 = true} := ⟨(), by decide +kernel⟩
private def R22_p2b : {_u : Unit // run T2_p2b 128 82 2 = true} := ⟨(), by decide +kernel⟩
private def R23_p2b : {_u : Unit // run T2_p2b 128 84 2 = true} := ⟨(), by decide +kernel⟩
private def R24_p2b : {_u : Unit // run T2_p2b 128 86 3 = true} := ⟨(), by decide +kernel⟩
private def R25_p2b : {_u : Unit // run T2_p2b 128 89 3 = true} := ⟨(), by decide +kernel⟩
private def R26_p2b : {_u : Unit // run T2_p2b 128 92 2 = true} := ⟨(), by decide +kernel⟩
private def R27_p2b : {_u : Unit // run T2_p2b 128 94 1 = true} := ⟨(), by decide +kernel⟩
private def R28_p2b : {_u : Unit // run T2_p2b 128 95 2 = true} := ⟨(), by decide +kernel⟩
private def R29_p2b : {_u : Unit // run T2_p2b 128 97 1 = true} := ⟨(), by decide +kernel⟩
private def R30_p2b : {_u : Unit // run T2_p2b 128 98 2 = true} := ⟨(), by decide +kernel⟩
private def R31_p2b : {_u : Unit // run T2_p2b 128 100 2 = true} := ⟨(), by decide +kernel⟩
private def R32_p2b : {_u : Unit // run T2_p2b 128 102 1 = true} := ⟨(), by decide +kernel⟩
private def R33_p2b : {_u : Unit // run T2_p2b 128 103 1 = true} := ⟨(), by decide +kernel⟩
private def R34_p2b : {_u : Unit // run T2_p2b 128 104 2 = true} := ⟨(), by decide +kernel⟩
private def R35_p2b : {_u : Unit // run T2_p2b 128 106 4 = true} := ⟨(), by decide +kernel⟩
private def R36_p2b : {_u : Unit // run T2_p2b 128 110 3 = true} := ⟨(), by decide +kernel⟩
private def R37_p2b : {_u : Unit // run T2_p2b 128 113 2 = true} := ⟨(), by decide +kernel⟩
private def R38_p2b : {_u : Unit // run T2_p2b 128 115 1 = true} := ⟨(), by decide +kernel⟩
private def R39_p2b : {_u : Unit // run T2_p2b 128 116 1 = true} := ⟨(), by decide +kernel⟩
private def R40_p2b : {_u : Unit // run T2_p2b 128 117 2 = true} := ⟨(), by decide +kernel⟩
private def R41_p2b : {_u : Unit // run T2_p2b 128 119 1 = true} := ⟨(), by decide +kernel⟩
private def R42_p2b : {_u : Unit // run T2_p2b 128 120 1 = true} := ⟨(), by decide +kernel⟩
private def R43_p2b : {_u : Unit // run T2_p2b 128 121 5 = true} := ⟨(), by decide +kernel⟩
private def R44_p2b : {_u : Unit // run T2_p2b 128 126 4 = true} := ⟨(), by decide +kernel⟩
private def R45_p2b : {_u : Unit // run T2_p2b 128 130 2 = true} := ⟨(), by decide +kernel⟩
private def R46_p2b : {_u : Unit // run T2_p2b 128 132 1 = true} := ⟨(), by decide +kernel⟩
private def R47_p2b : {_u : Unit // run T2_p2b 128 133 3 = true} := ⟨(), by decide +kernel⟩
theorem dead2_p2b : ∀ i < 136, Dead (item T2_p2b 128 i) := by
  intro i hi
  by_cases h0 : i < 9
  · exact run_ok R0_p2b.2 i (by omega) (by omega)
  by_cases h1 : i < 16
  · exact run_ok R1_p2b.2 i (by omega) (by omega)
  by_cases h2 : i < 23
  · exact run_ok R2_p2b.2 i (by omega) (by omega)
  by_cases h3 : i < 29
  · exact run_ok R3_p2b.2 i (by omega) (by omega)
  by_cases h4 : i < 34
  · exact run_ok R4_p2b.2 i (by omega) (by omega)
  by_cases h5 : i < 37
  · exact run_ok R5_p2b.2 i (by omega) (by omega)
  by_cases h6 : i < 41
  · exact run_ok R6_p2b.2 i (by omega) (by omega)
  by_cases h7 : i < 44
  · exact run_ok R7_p2b.2 i (by omega) (by omega)
  by_cases h8 : i < 47
  · exact run_ok R8_p2b.2 i (by omega) (by omega)
  by_cases h9 : i < 51
  · exact run_ok R9_p2b.2 i (by omega) (by omega)
  by_cases h10 : i < 53
  · exact run_ok R10_p2b.2 i (by omega) (by omega)
  by_cases h11 : i < 55
  · exact run_ok R11_p2b.2 i (by omega) (by omega)
  by_cases h12 : i < 58
  · exact run_ok R12_p2b.2 i (by omega) (by omega)
  by_cases h13 : i < 60
  · exact run_ok R13_p2b.2 i (by omega) (by omega)
  by_cases h14 : i < 62
  · exact run_ok R14_p2b.2 i (by omega) (by omega)
  by_cases h15 : i < 63
  · exact run_ok R15_p2b.2 i (by omega) (by omega)
  by_cases h16 : i < 66
  · exact run_ok R16_p2b.2 i (by omega) (by omega)
  by_cases h17 : i < 68
  · exact run_ok R17_p2b.2 i (by omega) (by omega)
  by_cases h18 : i < 72
  · exact run_ok R18_p2b.2 i (by omega) (by omega)
  by_cases h19 : i < 75
  · exact run_ok R19_p2b.2 i (by omega) (by omega)
  by_cases h20 : i < 80
  · exact run_ok R20_p2b.2 i (by omega) (by omega)
  by_cases h21 : i < 82
  · exact run_ok R21_p2b.2 i (by omega) (by omega)
  by_cases h22 : i < 84
  · exact run_ok R22_p2b.2 i (by omega) (by omega)
  by_cases h23 : i < 86
  · exact run_ok R23_p2b.2 i (by omega) (by omega)
  by_cases h24 : i < 89
  · exact run_ok R24_p2b.2 i (by omega) (by omega)
  by_cases h25 : i < 92
  · exact run_ok R25_p2b.2 i (by omega) (by omega)
  by_cases h26 : i < 94
  · exact run_ok R26_p2b.2 i (by omega) (by omega)
  by_cases h27 : i < 95
  · exact run_ok R27_p2b.2 i (by omega) (by omega)
  by_cases h28 : i < 97
  · exact run_ok R28_p2b.2 i (by omega) (by omega)
  by_cases h29 : i < 98
  · exact run_ok R29_p2b.2 i (by omega) (by omega)
  by_cases h30 : i < 100
  · exact run_ok R30_p2b.2 i (by omega) (by omega)
  by_cases h31 : i < 102
  · exact run_ok R31_p2b.2 i (by omega) (by omega)
  by_cases h32 : i < 103
  · exact run_ok R32_p2b.2 i (by omega) (by omega)
  by_cases h33 : i < 104
  · exact run_ok R33_p2b.2 i (by omega) (by omega)
  by_cases h34 : i < 106
  · exact run_ok R34_p2b.2 i (by omega) (by omega)
  by_cases h35 : i < 110
  · exact run_ok R35_p2b.2 i (by omega) (by omega)
  by_cases h36 : i < 113
  · exact run_ok R36_p2b.2 i (by omega) (by omega)
  by_cases h37 : i < 115
  · exact run_ok R37_p2b.2 i (by omega) (by omega)
  by_cases h38 : i < 116
  · exact run_ok R38_p2b.2 i (by omega) (by omega)
  by_cases h39 : i < 117
  · exact run_ok R39_p2b.2 i (by omega) (by omega)
  by_cases h40 : i < 119
  · exact run_ok R40_p2b.2 i (by omega) (by omega)
  by_cases h41 : i < 120
  · exact run_ok R41_p2b.2 i (by omega) (by omega)
  by_cases h42 : i < 121
  · exact run_ok R42_p2b.2 i (by omega) (by omega)
  by_cases h43 : i < 126
  · exact run_ok R43_p2b.2 i (by omega) (by omega)
  by_cases h44 : i < 130
  · exact run_ok R44_p2b.2 i (by omega) (by omega)
  by_cases h45 : i < 132
  · exact run_ok R45_p2b.2 i (by omega) (by omega)
  by_cases h46 : i < 133
  · exact run_ok R46_p2b.2 i (by omega) (by omega)
  exact run_ok R47_p2b.2 i (by omega) (by omega)
private def L1_0_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 0) 0x6108b39745a2 = true} := ⟨(), by decide +kernel⟩
private def L1_1_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 1) 0x725a073b169480006ba2976514038000469172ba548300005ba1206394758000417269ba548300003b7518294a0630002b45201986a730002b20145986a73000131a87452096b = true} := ⟨(), by decide +kernel⟩
private def L1_2_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 2) 0x274231697a085b0026ba4109385267001f45b862193a70001eba1896234750001ab839a15620470019708a3456192b0018ba597413628000274312697508ab0026b41a093652870025948361ab02570024b4a618209735002326387b95014a0022ba50164793820021865397a0421b0020ba4025976831001dba0195872364001cb681495a7023001bba92513786400017b7a023184596001687b1205436a90015ba108452796300142a98065173b40013ba80396241570021863597a1420b0020ba04259368710012b2a1465807390011ba9563128704001f45b862173a90001eba1896254730001dba0195862374001cb681495270a3001bba92513486700010b17350624a98000f0293851b4a76000eba7540189623001ab839a15420670019708a3452196b0018ba59741862300017b7a023194586001687b1205a36490015ba108456792300142a98065b73140013ba80396541270012b2a1465307890011ba95631087240010b17350694a28000f029385174ab6000eba7540129683000d5b60412389a7000cba8731594062000b5a3b46109872000aba57894236010009b4597280a1360008ab1827035469 = true} := ⟨(), by decide +kernel⟩
private def L1_3_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 3) 0x59586a412b7930005898173046a25b0059584a612b7930005898371046a25b005898173406a25b005898371406a25b00578a017b923564005324906a75b381005324609a75b381005165a7b48920310056a681790b423500541540a96237b80053249067a5b3810056a671809b42350055b237a4986105005324a07695b3810052b6239087a1450056a671890b4235005415a0496237b80053246097a5b3810056a681709b42350055b2a73498610500532470a695b3810052b6932087a145005165a7b849203100541540a69237b8005324a07965b3810052b6239807a145005415a0469237b800532470a965b3810052b6932807a145005165478ab92031005165874ab920310050b5218309674a004e64398a52071b004c28631b9a5740004e643985a2071b004db28364a95071004c286319ba5740004db2836a495071004f0b523897641a004bb35612a07894003f859371206b4a003a27058361ba49003b05372981a4b6004127816045b9a3003eba41362950870043865031729a4b0039b18675920a43004172816405b9a30040b8904a253617003f859372106b4a003eba4132695087003da814370926b5003cba2068917453003a27058631ba490043865037129a4b0039b18679520a430040b89042a53617003da814307926b5003cba20698174530044178243a96b050042b6a12473098500388713590b4a620037ba5960742381004e64893a52071b004c28136b9a5740004e648935a2071b004db26384a95071004c281369ba5740004db2638a495071004f0b325897641a004bb31652a07894003f857391206b4a003a27850361ba49003b05273981a4b6004127618045b9a3003eba31462950870043863051729a4b0039b17685920a43004172618405b9a30040b8409a253617003f857392106b4a003eba3142695087003da834170926b5003cba6028917453003a27850631ba490043863057129a4b0039b17689520a430040b84092a53617003da834107926b5003cba60298174530044174283a96b050042b621a473098500388753190b4a620037ba6950742381004f0b829537641a004e64a95382071b004db2a348695071004e6459a382071b004db243a8695071004c28b3961a5740004c2893b61a5740004bb326a5107894004a4a783596210b0047b16254a97830004903a25764b9810048ba23781596040047b142a65978300046a3b7298564010045ba6317859420004a4a387596210b0047b15264a9783000490352a764b9810048ba73281596040047b1a2465978300046a327b98564010045ba136785942000441732a8496b050043681075329a4b0043687015329a4b0042b6417a230985004172014865b9a30040b820a9453617003f851329706b4a003eba6124395087003da804713926b5003cba9082617453004172410865b9a30040b8a029453617003f852319706b4a003eba2164395087003da874013926b5003cba8092617453003a27356081ba49003b05978321a4b60039b15698720a43003a27653081ba490039b19658720a4300388793015b4a620037ba0975642381004f0b829357641a004e64a95832071b004db2a346895071004e6459a832071b004db243a6895071004c28b3916a5740004c2893b16a5740004bb326a1507894004a4a783956210b0047b1625a497830004903a25674b9810048ba23718596040047b142a56978300046a3b7289564010045ba6318759420004a4a387956210b0047b1526a49783000490352a674b9810048ba73218596040047b1a2456978300046a327b89564010045ba136875942000441732a4896b050043681073529a4b0043687013529a4b0042b64172a30985004172014685b9a30040b820a4953617003f851327906b4a003eba6123495087003da804731926b5003cba9086217453004172410685b9a30040b8a024953617003f852317906b4a003eba2163495087003da874031926b5003cba8096217453003a27356801ba49003b05978231a4b60039b15697820a43003a27653801ba490039b19657820a4300388793051b4a620037ba0976542381002f429637a158b0002f423697a158b0002a6507483219ba002b214b9765a380003182b0916547a3003646850a273b19002eb9a62137408500318290b16547a3003646058a273b19002eb926a137408500321972b60843a5003219b2760843a50029b824375961a0003128b0961547a30035b5632a7814900031281069b547a30030b48a71356092002f42963a7158b00036468502a73b19002eb9a6231740850035b52367a8149000345a237b4168900033ba5340297816002f4276a39158b0002eb91632a74085002d429ab8517603002cba302746815900312890b61547a30035b5236a7814900031286019b547a30030b47a81356092002f42369a7158b00036460582a73b19002eb926a31740850035b56327a8149000345a732b4168900033ba4350297816002f42a6739158b0002eb93612a74085002d42ba98517603002cba2037468159002a6507438219ba00321972b06843a5003219b2706843a50029b824357961a0003128106b9547a30030b48a73156092002f4276a93158b0002eb9163a274085002d429ab5817603002cba3024768159003128601b9547a30030b47a83156092002f42a6793158b0002eb9361a274085002d42ba95817603002cba2034768159002a6587304219ba002b217b6495a3800029b874523961a0002a6537804219ba0029b854723961a0002853814b76290a = true} := ⟨(), by decide +kernel⟩
private def L1_4_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 4) 0x64a089b7613245006b97423018ba560067a09315b847260064a389b7160245005e08541b96273a006b9142307b8a5600635903648b7a120064a689b70312450064a389b7061245006004b179a25368006b9b4230718a560063580364b79a120067a89315b04726006b9142308b7a560064a689b71302450064a189b7603245005e06541b98273a0064a089b731624500600ab179452368006358036497ba120064a189b7306245005e09541b82673a005e08541b26973a006357036498ba12006004b17952a368006005b1794a2368005bb79136082a54006aa84931526b70006250a1984b7623006aa84931625b70006256a19b487023006852467908b3a1006256a19b784023006250a1987b4623005d4a6839b217050067a0931b587426006b97423108ab560064a089b67123450064a389b1762045005e085419b6723a006aa5493816b270006257a196b408230064a789b0623145006aa149358b267000697329a86154b00064a389b126704500619862530a174b006aa149352b8670006258a194b60723006b974231a80b560065085a62b379410064a089b6217345006aa54938b6127000697329a85164b00064a189b26037450061936250a7814b0064a789b0326145006009b17a432568006859467203b8a10067a0931b78542600665a47918036b2006258a19406b7230065085a6273b9410064a189b2306745006193625087a14b005e08541976b23a006257a19604b82300619862531a074b006005b1734a2968005ca7b862905134006aa54931862b70006257a19b64802300685046792b83a1006aa64931852b70006254a19b678023006254a19807b623006257a19804b623005d4b6839a12705006b9142370ba85600635903684ba712006b9042371ab8560065075a682b9341006b91423a8b70560065035a6b28974100635403689ab7120065025a6879b341006357036a98b412005f6a5397b142080064a689b07321450064a389b0762145006004b17a923568006aa8493512b670006250a1948b67230064a789b6021345006aa149385b627000697629a83514b00064a389b216074500619862503a714b00685046729b38a1006b9042317a8b560065075a628b39410067a5931b0784260067a7931b0584260066584791a306b2006aa149362b857000625ba194806723006b9a4231708b5600650b5a628739410064a689b2130745006aab493851627000697529a83614b00064a289b607134500619a625038714b0064a789b1326045005e0b541987623a00625ba1967048230064a289b1376045006190625381a74b006004b17352a968006250a1967b4823006191625380a74b005e0754198b623a005ca9b862750134006aa149325b6870006258a19b467023006aa149326b587000625ba198407623006258a19b76402300625ba198704623006858467902b3a1005d496832b71a05006b9b423701a856006358036b47a912006b97423a18b0560065085a6b239741006b9a423710b85600650b5a68279341006358036a97b4120065085a6973b24100635a036894b712005f615397ba42080064a189b6702345006b9142380ba7560064a689b17320450067a8931b507426005e065419b8723a006aa8493612b570006256a194b807230064a189b6207345006aa64938b5127000697129a85364b00064a089b2613745006193625a07184b006aa6493815b270006254a196b70823006b914238ab07560065035a62b879410064a689b1237045006aab493581267000697129a86354b00064a289b067314500619a625308174b0067a8931b705426005e06541978b23a006256a19408b7230064a089b2316745006193625a17084b006254a19607b8230065035a6278b9410064a289b037614500619a625318074b00600ab173452968006852467308b9a100665047918a36b2006003b17a492568005ca0b862975134006aa54931268b70006254a198b70623006aa64931258b70006254a19b876023006257a19b84602300685046798b23a1006257a198b40623005d4b683921a705006b904237ba18560063540368ba9712006b914237ab08560065025a68b97341006b91423a7b80560065025a6b8937410063590368ab47120065075a689b2341006359036a8b7412005f6b539714a208006b9b4237a10856006358036ba74912006b9b423a7180560065085a6b932741006b9a4237b0185600650b5a68972341006358036ab794120065085a69b3724100635a0368b49712005f6153974ab2080064a789b6120345006b9042318a7b560067a5931b8704260064a789b1623045005e0b541967823a006aa149386b527000625ba1964078230064a689b0237145006aab493681257000697629a81534b00064a289b16730450061906253a1874b006aa149368b257000625ba194608723006b9a4231807b5600650b5a623789410064a689b2031745006aab493861527000697529a81634b00064a289b6170345006190625a31784b0064a389b0267145006004b17a329568006250a1946b87230064a389b2061745006191625a30784b00685046723b98a10065075a623b89410067a7931b850426006658479103a6b2006004b173a25968006250a1964b78230061916253a0874b005e0754196b823a005ca9b8620571340064a189b3702645005e095418b2763a006358036947ab120064a089b371264500600ab174953268006005b1749a3268006357036948ab12006004b175923a68005e085412b6793a005bb7913068a254006256a197b804230068524670983ba1006250a1978b6423005d4a683b9271050064a789b3021645006009b174a35268006258a190467b230064a189b32076450061936258071a4b0068594670238ba10065085a67239b410067a09317b8452600665a47981063b2006005b1743a9268006257a190648b2300619862513a704b005e085417962b3a005ca7b869201534006254a190876b23006257a190846b23005d4b683a91720500635403698a7b120065025a67893b410063570369a84b12005f6a539b7124080064a789b3120645005e0b541897263a00625ba1976084230064a289b31706450061906258317a4b006004b175329a68006250a1976b84230061916258307a4b005e0754189b263a005ca9b8672510340068584670923ba100625ba197806423006258a197b60423005d49683b27a1050063580369a74b120065085a67932b4100635a0369847b12005f61539b7a24080064a089b321764500600ab1743592680068524670389ba10067a89317b0452600665047981a63b2006254a190678b230065035a67289b410064a289b307164500619a625138704b005e065417982b3a006256a190487b230061936251a7804b006003b174a95268005ca0b869271534006009b17453a26800635403697a8b12005e0b541827963a006009b175432a68005bb691307a8254006258a190764b23005d49683ab71205005e09541872b63a006256a19708b4230061936258170a4b006003b175492a68005ca2b867915034006258a19706b423005d49683ba7210500635a0369748b12005f67539ba21408005e095417826b3a006256a190784b23006193625187a04b006003b17459a268005ca2b869710534005e08541276b93a005bb79130a86254005d47683ba92105005e085417269b3a005ca7b869102534005d4b683a719205005f6a539b217408005e0754182b963a005ca9b867152034005bb7913a082654005d47683ab91205005ca7b861905234005bba9130768254005a094365a8127b = true} := ⟨(), by decide +kernel⟩
private def L1_5_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 5) 0x704a59b876210300782179a6b3405800740642781a59b300782176a9b3405800740648721a59b3007508ab46937215007508a64b937215006f9025867a134b00704a59b86721030078217ba39640580073b3174a69285000782173ab9640580073b31a47692850007508a943b67215007508a349b67215006eb489510637a200782179a63b40580074064278a159b30078217ba36940580073b3174a9628500077428b750a96130076b72a09843615007406417a8259b30073b31649a72850007264905ab173820071b15609a2473800782176a93b40580074064872a159b300782173ab6940580073b31a47962850007742857b0a96130076b7290a8436150074064a718259b30073b31946a728500072649a50b173820071b15906a24738007508ab46397215007508a64b397215006f902586a7134b007508a9436b7215007508a3496b7215006eb489516037a2007406417a2859b30073b316497a2850007264905a1b73820071b156092a47380074064a712859b30073b319467a28500072649a501b73820071b159062a473800704a57b6982103006f90278a56134b00704a56b7982103006eb480569137a2006f902a8756134b006eb486509137a2006d13a8072b9456006cb534960812a7 = true} := ⟨(), by decide +kernel⟩
private def L1_6_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 6) 0x84194a76280b350083b921580743a600827294136a0b850081ba27096184350080b20756a84391007fab9420638751007eba018253946700827294136a0b580081ba2709618453007db96832a54107007cba90784621530080b20756a84319007fab9420638715007eba0182539476007db96832a54170007cba9078462135007b52b70684913a007aba47096215380079b146359a0278 = true} := ⟨(), by decide +kernel⟩
private def L1_7_p2b : {_u : Unit // level T2_p2b 128 136 (item T1_p2b 92 7) 0x876b94370a25810086ba84210396750085b5a018296734 = true} := ⟨(), by decide +kernel⟩
theorem dead1_p2b : ∀ i < 8, Dead (item T1_p2b 92 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_p2b L1_0_p2b.2
  · exact level_ok dead2_p2b L1_1_p2b.2
  · exact level_ok dead2_p2b L1_2_p2b.2
  · exact level_ok dead2_p2b L1_3_p2b.2
  · exact level_ok dead2_p2b L1_4_p2b.2
  · exact level_ok dead2_p2b L1_5_p2b.2
  · exact level_ok dead2_p2b L1_6_p2b.2
  · exact level_ok dead2_p2b L1_7_p2b.2
private def L0_0_p2b : {_u : Unit // level T1_p2b 92 8 P2b 0x5b86451029a730006ba91024876530007ba98702634510005b86102459a730006ba92481076530005b10286459a730004a4263508b9170003ba65189723040002ba98410572630001ba98763520410000ba9876542103 = true} := ⟨(), by decide +kernel⟩
theorem dead_p2b : Dead P2b := level_ok dead1_p2b L0_0_p2b.2
def T1_p2c : ℕ := 0x50520c0a40461148080b0001980e00830949060900000006501604ca040700000000001b015b0205
def T2_p2c : ℕ := 0x43040522821412110c0a60e45070b81a41440921120c0d00a811a5070cc10a8090682842220a0839425070c00060250430115208a0071626050b00084660445010c0e00940476050c0006285404121210700264a86050b000e1030222820509401aa506050c0008c03202842422181896816050c00000061450844228800d4387030b00072048829020a05802c3096050b00050245420311809204a0366050b0000001e010609405204506c70309000a1094180a30808c068c096050c00000032020c1811180e814a7030a0005404813800c40920788e06050c0000006202901890a40700a37030b000c106015404881110744166050c0000002c022220908301e3127030a0000005214482180b002c12a7030b0000008125402501a411111c7030c0000000003022601a011912c8010a0000005283402a00700454627030b0000000001610d008504606c801090000009802480c40930614c27030c00000000026220c1a00250368010a00000000044c1180890322588010b0000005063401901280621077030b0000000001890b008601a1c880109000000a024812a00d208c1927030c0000000003120510460382928010a00000000064423020a1c06418010b00000000060210a0a60430368010b
private def R0_p2c : {_u : Unit // run T2_p2c 116 0 6 = true} := ⟨(), by decide +kernel⟩
private def R1_p2c : {_u : Unit // run T2_p2c 116 6 6 = true} := ⟨(), by decide +kernel⟩
private def R2_p2c : {_u : Unit // run T2_p2c 116 12 4 = true} := ⟨(), by decide +kernel⟩
private def R3_p2c : {_u : Unit // run T2_p2c 116 16 2 = true} := ⟨(), by decide +kernel⟩
private def R4_p2c : {_u : Unit // run T2_p2c 116 18 2 = true} := ⟨(), by decide +kernel⟩
private def R5_p2c : {_u : Unit // run T2_p2c 116 20 2 = true} := ⟨(), by decide +kernel⟩
private def R6_p2c : {_u : Unit // run T2_p2c 116 22 2 = true} := ⟨(), by decide +kernel⟩
private def R7_p2c : {_u : Unit // run T2_p2c 116 24 2 = true} := ⟨(), by decide +kernel⟩
private def R8_p2c : {_u : Unit // run T2_p2c 116 26 2 = true} := ⟨(), by decide +kernel⟩
private def R9_p2c : {_u : Unit // run T2_p2c 116 28 2 = true} := ⟨(), by decide +kernel⟩
private def R10_p2c : {_u : Unit // run T2_p2c 116 30 1 = true} := ⟨(), by decide +kernel⟩
private def R11_p2c : {_u : Unit // run T2_p2c 116 31 1 = true} := ⟨(), by decide +kernel⟩
theorem dead2_p2c : ∀ i < 32, Dead (item T2_p2c 116 i) := by
  intro i hi
  by_cases h0 : i < 6
  · exact run_ok R0_p2c.2 i (by omega) (by omega)
  by_cases h1 : i < 12
  · exact run_ok R1_p2c.2 i (by omega) (by omega)
  by_cases h2 : i < 16
  · exact run_ok R2_p2c.2 i (by omega) (by omega)
  by_cases h3 : i < 18
  · exact run_ok R3_p2c.2 i (by omega) (by omega)
  by_cases h4 : i < 20
  · exact run_ok R4_p2c.2 i (by omega) (by omega)
  by_cases h5 : i < 22
  · exact run_ok R5_p2c.2 i (by omega) (by omega)
  by_cases h6 : i < 24
  · exact run_ok R6_p2c.2 i (by omega) (by omega)
  by_cases h7 : i < 26
  · exact run_ok R7_p2c.2 i (by omega) (by omega)
  by_cases h8 : i < 28
  · exact run_ok R8_p2c.2 i (by omega) (by omega)
  by_cases h9 : i < 30
  · exact run_ok R9_p2c.2 i (by omega) (by omega)
  by_cases h10 : i < 31
  · exact run_ok R10_p2c.2 i (by omega) (by omega)
  exact run_ok R11_p2c.2 i (by omega) (by omega)
private def L1_0_p2c : {_u : Unit // level T2_p2c 116 32 (item T1_p2c 80 0) 0xb9a068357412 = true} := ⟨(), by decide +kernel⟩
private def L1_1_p2c : {_u : Unit // level T2_p2c 116 32 (item T1_p2c 80 1) 0x5b47932a601580004ba952804631700030a32546b81970002ba530982716400030a32546981b70002ba53098671240001b5413a280679 = true} := ⟨(), by decide +kernel⟩
private def L1_2_p2c : {_u : Unit // level T2_p2c 116 32 (item T1_p2c 80 2) 0x1109136a854b270016b62a97485013001841537b608a29000db9605748a1230016b62a9478501300137258b4906a130012ba05329671480018415376b08a29000db9605478a12300137258b9406a130012ba05392671480017b072a6149583000893547b810a260007ba36578194020016b2659748a013000f7395480261ba000eba62107438590015b0964832a5710014ba986415730200137256b9408a130012ba0739265148000ab203597a81460009ba98674503120016b2659478a013000f7395408261ba000eba62170438590015b09a483265710014ba986145730200137256b4908a130012ba0732965148000ab203579a81460009ba9864750312001110946a853b270010b6a874903125000f7396480251ba000eba6310742859000db69a57480123000cb1958a627304000bba6081934275000f7396408251ba000eba6317042859000ab208579a31460009ba9064758312000db69a54780123000cb19586a27304000bba6089134275000ab208597a31460009ba9067458312000893507b814a260007ba39578164020006b51a30762984 = true} := ⟨(), by decide +kernel⟩
private def L1_3_p2c : {_u : Unit // level T2_p2c 116 32 (item T1_p2c 80 3) 0x1e6ba195280374001d4208953671ab001d4238750691ab00197a5b10863924001d4298057631ab001d4298750631ab001b5b918430a276001d4238057691ab001d4208359671ab001e6ba12598037400197a5b80163924001d4278359601ab00197a1b50368924001d4278953601ab001b5b8194a03276001b5ba184309276001b5b81a490327600197a1b305689240003b63405a82791001d42580976a13b001d42587906a13b001b5b41893072a6001d429850a6317b001fb147308692a5001d42387a06915b001ab9438207651a001e6b915a782304001e6b917a582304001cb4a630759128001d42380a76915b001fb147803692a5001d4298a056317b001ab9632017458a001d427853a6019b00197a1b05268934001d4278a356019b001ab9832417056a001b5ba187309246001ab9831427056a00197a1b250689340005ba6243709851001d42589036a17b001e6b519a287304001d42587306a19b00197a0b15862934001d420859a6713b001fb137409682a5001d42a87306519b001ab9238407156a001d42083a96715b001fb187409632a5001d42a89036517b001ab9236047158a001d427859a6013b001b5b81497032a6001d42783a96015b001ab9834267051a001e6b719a285304001cb436a0957128001b5b81a7903246001ab9831627054a00197a2b158609340005ba4263907851001d42580376a19b001e6b512a987304001d42583096a17b00197a0b58362914001d42089a36715b001fb187904632a5001d42a83096517b001ab9234067158a001d4208a956713b001fb137904682a5001d42a80376519b001ab9230487156a001d42789a36015b001b5b8197a03246001d4278a956013b001ab9832617054a001e6b712a985304001cb43690a57128001b5b81794032a6001ab9836247051a00197a2b583609140005ba4293607851001e6b215a789304001d420853a6719b001d423850a6917b00197a5b08263914001d42980a76315b001fb197803642a5001d4238a056917b001ab9432017658a001d4208a356719b001fb197308642a5001d42a80976513b001ab9230687154a001d42987a06315b001b5b918730a246001e6b217a589304001cb4963075a128001d42a87906513b001ab9238607154a00197a5b28063914001ab9638207451a001b5b71893042a60005ba9243706851001d42589736a10b001b5b4198a07236001d42583796a10b00197a0b51362984001b5b418a30729600197a0b31562984001b5b41a89072360003b65403a89721001d429857a6310b001b5b914870a236001e6ba197280354001cb406a3952178001d42a83796510b001ab9234867150a00197a5b12863904001ab9631827450a001b5b71a89042360005ba3264905871001d423857a6910b00197a5b01263984001d4238a756910b001ab9432817650a00197a5b21063984001ab9431827650a001b5b718a3042960005ba3246705891001e6ba12798035400197a5b82163904001d4298a756310b001ab9632817450a001d42a89736510b001ab9236847150a001b5b917840a236001cb40693a52178001b5b7198a042360005ba329460587100197a3b01265984001b5b814a703296001b5ba1487092360003b6045398a72100197a1b52368904001ab9136847250a001b5ba1784092360005ba6234509871001b5b817a403296001ab9134867250a00197a2b513609840005ba423650789100197a1b325689040003b63409a8275100197a3b210659840005ba624570983100197a2b315609840005ba42659078310003b6049358a7210005ba62543098710003b69403a857210000b70598a46132 = true} := ⟨(), by decide +kernel⟩
theorem dead1_p2c : ∀ i < 4, Dead (item T1_p2c 80 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_p2c L1_0_p2c.2
  · exact level_ok dead2_p2c L1_1_p2c.2
  · exact level_ok dead2_p2c L1_2_p2c.2
  · exact level_ok dead2_p2c L1_3_p2c.2
private def L0_0_p2c : {_u : Unit // level T1_p2c 80 4 P2c 0x3b617593a02840002ba96510837420001ba98741502630000ba9876531042 = true} := ⟨(), by decide +kernel⟩
theorem dead_p2c : Dead P2c := level_ok dead1_p2c L0_0_p2c.2
def T1_g0 : ℕ := 0x55038032b00070000001540e0043068a02090006805404304074889040ba026103012442282828051c00028810a06800d0199031a0000000c402501604ca0118
def T2_g0 : ℕ := 0x8424a240521200e5038000c000000d40a088828300c40688457020c00000000060854018a12104c1198000b000000c18a2090288412804a8497020c0000000002922412280340193508000a0000000004602421c802c00b4588000b000000000c802820990450231c18000c00000000040c24212608a0854168000b0000000008034481410d20263428000c000b0080a4822421c012310c5126040c000c0882440518411804e02928c6040c0000006804303201900e20850a97020b0000009405104603081260291b07020c000000a484424091440d000e0e87020c0000004882482031290c101a01d7020b00000081241124423011c0070b47020c00000000040624218a1440231138000b000000c207004c040b0a8058c0c7020c000000000e008194811050619038000c00000000049421214413005103c8000b00000000080c4424091880782498000c8c08126404112301901430540785050cd018124902111140700430250995050c88420512111406404301900ec055041c00081143030221811405202e4926030ca109406044c03012a02480512465041c000830444411118094052007a146021c0008a042230222412808e0310726030c5104243201841481030a20299305041c000a0142441129418102300d0476030c000c0154049042440a18806960c6030c00098084480a5402500c80438706021c000c20a089028418143201099c06021c000000d048304221280a40613217010c0008a050448143022416002942a6021c0000008424b04442c01600510697010c000000c08a209108818060928587001c000000c10a206403802122052387001c0004883282810d008604c01a8896030c000000c044a041140a324032c607010c00050928821119004c03401a8386030c0004484112502090c10620071616021b0000008a085280941824818890c7010c000c80a4090180a7001841189226021c0000006045014224181140524b07001b000000c0414811408c02900720e7001c00000083245034006804600b4c27010c00088150242120310909a0628076030c0000004c04301851600a80232a27010b000000a202141d00a10620384317010c0008066012241050a308c0198456030c000c20a029048c07801601099126030c0000003022842502091450832317010a00000049040a1811580e008c2897010b000000a118444093400c10520637010c0000009018604481500930452617010c000e004302822282111180d0a146021c0000007004052211441030911297001b000c02a08940811700490445c286030c00000040c2422181160c800b0aa7010b000c40a102c01340920580464516030c0005041481221110a10640383a06021b000d0084281480908506400ea246021c0000003802600c40a10980340aa7001a000c80a0192081870045040cc426021c000000e009018488304110d4a127010c00000051040922121218105101d7001b0000004424142111c00580328547001c000a0850240c10904602a01328a6021c0000006044822e020a0460133037010b000a808506202482141410c42436021c0000001c00b008a0850260132c27001a000000c028906014140510385307001c000000d02a104444110980524387010c000000c14a808604a02281218237010c00000050241430815003101a1b07001b000000a804812211a00c801508b7001c000000d006104c04091841425217001c000000c0498085082a520340b017010c0000009808244842d00a80460877010c0000004211820a40890680323a07001b000000882602510444428032c037001c000000c04a2194080a2840078947010c00000098168044440324103140d7010c000000c112902281180c805203c7010c00000041840521114802900e2897001b000000a046024503802600452497001c000000c805204422481c00454707001c
private def R0_g0 : {_u : Unit // run T2_g0 128 0 18 = true} := ⟨(), by decide +kernel⟩
private def R1_g0 : {_u : Unit // run T2_g0 128 18 9 = true} := ⟨(), by decide +kernel⟩
private def R2_g0 : {_u : Unit // run T2_g0 128 27 12 = true} := ⟨(), by decide +kernel⟩
private def R3_g0 : {_u : Unit // run T2_g0 128 39 11 = true} := ⟨(), by decide +kernel⟩
private def R4_g0 : {_u : Unit // run T2_g0 128 50 9 = true} := ⟨(), by decide +kernel⟩
private def R5_g0 : {_u : Unit // run T2_g0 128 59 4 = true} := ⟨(), by decide +kernel⟩
private def R6_g0 : {_u : Unit // run T2_g0 128 63 4 = true} := ⟨(), by decide +kernel⟩
private def R7_g0 : {_u : Unit // run T2_g0 128 67 10 = true} := ⟨(), by decide +kernel⟩
private def R8_g0 : {_u : Unit // run T2_g0 128 77 10 = true} := ⟨(), by decide +kernel⟩
private def R9_g0 : {_u : Unit // run T2_g0 128 87 1 = true} := ⟨(), by decide +kernel⟩
theorem dead2_g0 : ∀ i < 88, Dead (item T2_g0 128 i) := by
  intro i hi
  by_cases h0 : i < 18
  · exact run_ok R0_g0.2 i (by omega) (by omega)
  by_cases h1 : i < 27
  · exact run_ok R1_g0.2 i (by omega) (by omega)
  by_cases h2 : i < 39
  · exact run_ok R2_g0.2 i (by omega) (by omega)
  by_cases h3 : i < 50
  · exact run_ok R3_g0.2 i (by omega) (by omega)
  by_cases h4 : i < 59
  · exact run_ok R4_g0.2 i (by omega) (by omega)
  by_cases h5 : i < 63
  · exact run_ok R5_g0.2 i (by omega) (by omega)
  by_cases h6 : i < 67
  · exact run_ok R6_g0.2 i (by omega) (by omega)
  by_cases h7 : i < 77
  · exact run_ok R7_g0.2 i (by omega) (by omega)
  by_cases h8 : i < 87
  · exact run_ok R8_g0.2 i (by omega) (by omega)
  exact run_ok R9_g0.2 i (by omega) (by omega)
private def L1_0_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 0) 0x94231697a085b000445b862193a7000094312697508ab0008948361ab02570007b4a618209735000626387b95014a0005865397a0421b0003ba01958723640002b681495a7023000187b1205436a90005863597a1420b000445b862173a900003ba01958623740002b681495270a300000293851b4a76000187b1205a36490000029385174ab6 = true} := ⟨(), by decide +kernel⟩
private def L1_1_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 1) 0x31586a412b7930003098173046a25b0031584a612b7930003098371046a25b003098173406a25b003098371406a25b002c24906a75b381002c24609a75b381002a65a7b4892031002fa681790b4235002d1540a96237b8002c249067a5b381002fa671809b4235002eb237a4986105002c24a07695b381002bb6239087a145002fa671890b4235002d15a0496237b8002c246097a5b381002fa681709b4235002eb2a734986105002c2470a695b381002bb6932087a145002a65a7b8492031002d1540a69237b8002c24a07965b381002bb6239807a145002d15a0469237b8002c2470a965b381002bb6932807a145002a65478ab92031002a65874ab92031002864398a52071b002628631b9a57400028643985a2071b0027b28364a950710026286319ba57400027b2836a49507100290b523897641a001b859371206b4a001627058361ba49001705372981a4b6001d27816045b9a3001aba4136295087001f865031729a4b0015b18675920a43001d72816405b9a3001cb8904a253617001b859372106b4a001aba41326950870019a814370926b50018ba2068917453001627058631ba49001f865037129a4b0015b18679520a43001cb89042a536170019a814307926b50018ba20698174530020178243a96b05001eb6a12473098500148713590b4a62002864893a52071b002628136b9a57400028648935a2071b0027b26384a950710026281369ba57400027b2638a49507100290b325897641a001b857391206b4a001627850361ba49001705273981a4b6001d27618045b9a3001aba3146295087001f863051729a4b0015b17685920a43001d72618405b9a3001cb8409a253617001b857392106b4a001aba31426950870019a834170926b50018ba6028917453001627850631ba49001f863057129a4b0015b17689520a43001cb84092a536170019a834107926b50018ba60298174530020174283a96b05001eb621a473098500148753190b4a6200290b829537641a002864a95382071b0027b2a34869507100286459a382071b0027b243a8695071002628b3961a574000262893b61a574000254a783596210b0022b16254a97830002403a25764b9810023ba23781596040022b142a65978300021a3b72985640100254a387596210b0022b15264a9783000240352a764b9810023ba73281596040022b1a2465978300021a327b985640100201732a8496b05001f681075329a4b001f687015329a4b001eb6417a230985001d72014865b9a3001cb820a9453617001b851329706b4a001aba61243950870019a804713926b50018ba9082617453001d72410865b9a3001cb8a029453617001b852319706b4a001aba21643950870019a874013926b50018ba8092617453001627356081ba49001705978321a4b60015b15698720a43001627653081ba490015b19658720a4300148793015b4a6200290b829357641a002864a95832071b0027b2a34689507100286459a832071b0027b243a6895071002628b3916a574000262893b16a574000254a783956210b0022b1625a497830002403a25674b9810023ba23718596040022b142a56978300021a3b72895640100254a387956210b0022b1526a49783000240352a674b9810023ba73218596040022b1a2456978300021a327b895640100201732a4896b05001f681073529a4b001f687013529a4b001eb64172a30985001d72014685b9a3001cb820a4953617001b851327906b4a001aba61234950870019a804731926b50018ba9086217453001d72410685b9a3001cb8a024953617001b852317906b4a001aba21634950870019a874031926b50018ba8096217453001627356801ba49001705978231a4b60015b15697820a43001627653801ba490015b19657820a4300148793051b4a62000d429637a158b0000d423697a158b0000a214b9765a380000e82b0916547a3001346850a273b19000cb9a621374085000e8290b16547a3001346058a273b19000cb926a1374085000f1972b60843a5000f19b2760843a5000e28b0961547a30012b5632a781490000e281069b547a3000d42963a7158b00013468502a73b19000cb9a6231740850012b52367a8149000115a237b4168900010ba5340297816000d4276a39158b0000cb91632a74085000b429ab8517603000e2890b61547a30012b5236a781490000e286019b547a3000d42369a7158b00013460582a73b19000cb926a31740850012b56327a8149000115a732b4168900010ba4350297816000d42a6739158b0000cb93612a74085000b42ba98517603000f1972b06843a5000f19b2706843a5000e28106b9547a3000d4276a93158b0000cb9163a274085000b429ab5817603000e28601b9547a3000d42a6793158b0000cb9361a274085000b42ba95817603000a217b6495a380 = true} := ⟨(), by decide +kernel⟩
private def L1_2_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 2) 0x3ba089b7613245004297423018ba56003ea09315b84726003ba389b7160245003508541b96273a00429142307b8a56003a5903648b7a12003ba689b7031245003ba389b7061245003704b179a2536800429b4230718a56003a580364b79a12003ea89315b0472600429142308b7a56003ba689b7130245003ba189b7603245003506541b98273a003ba089b731624500370ab179452368003a58036497ba12003ba189b7306245003509541b82673a003508541b26973a003a57036498ba12003704b17952a368003705b1794a23680032b79136082a540041a84931526b70003950a1984b76230041a84931625b70003956a19b487023003f52467908b3a1003956a19b784023003950a1987b462300344a6839b21705003ea0931b587426004297423108ab56003ba089b6712345003ba389b17620450035085419b6723a0041a5493816b270003957a196b40823003ba789b06231450041a149358b267000407329a86154b0003ba389b126704500389862530a174b0041a149352b8670003958a194b607230042974231a80b56003c085a62b37941003ba089b62173450041a54938b6127000407329a85164b0003ba189b26037450038936250a7814b003ba789b0326145003709b17a432568003f59467203b8a1003ea0931b785426003d5a47918036b2003958a19406b723003c085a6273b941003ba189b2306745003893625087a14b003508541976b23a003957a19604b82300389862531a074b003705b1734a29680033a7b8629051340041a54931862b70003957a19b648023003f5046792b83a10041a64931852b70003954a19b678023003954a19807b623003957a19804b62300344b6839a1270500429142370ba856003a5903684ba71200429042371ab856003c075a682b9341004291423a8b7056003c035a6b289741003a5403689ab712003c025a6879b341003a57036a98b41200366a5397b14208003ba689b0732145003ba389b0762145003704b17a9235680041a8493512b670003950a1948b6723003ba789b60213450041a149385b627000407629a83514b0003ba389b216074500389862503a714b003f5046729b38a100429042317a8b56003c075a628b3941003ea5931b078426003ea7931b058426003d584791a306b20041a149362b857000395ba19480672300429a4231708b56003c0b5a62873941003ba689b21307450041ab493851627000407529a83614b0003ba289b607134500389a625038714b003ba789b132604500350b541987623a00395ba196704823003ba289b1376045003890625381a74b003704b17352a968003950a1967b4823003891625380a74b00350754198b623a0033a9b8627501340041a149325b6870003958a19b4670230041a149326b587000395ba198407623003958a19b76402300395ba198704623003f58467902b3a10034496832b71a0500429b423701a856003a58036b47a912004297423a18b056003c085a6b23974100429a423710b856003c0b5a68279341003a58036a97b412003c085a6973b241003a5a036894b7120036615397ba4208003ba189b670234500429142380ba756003ba689b1732045003ea8931b5074260035065419b8723a0041a8493612b570003956a194b80723003ba189b62073450041a64938b5127000407129a85364b0003ba089b2613745003893625a07184b0041a6493815b270003954a196b708230042914238ab0756003c035a62b87941003ba689b12370450041ab493581267000407129a86354b0003ba289b067314500389a625308174b003ea8931b705426003506541978b23a003956a19408b723003ba089b2316745003893625a17084b003954a19607b823003c035a6278b941003ba289b037614500389a625318074b00370ab173452968003f52467308b9a1003d5047918a36b2003703b17a4925680033a0b8629751340041a54931268b70003954a198b706230041a64931258b70003954a19b876023003957a19b846023003f5046798b23a1003957a198b4062300344b683921a7050042904237ba1856003a540368ba97120042914237ab0856003c025a68b97341004291423a7b8056003c025a6b893741003a590368ab4712003c075a689b2341003a59036a8b741200366b539714a20800429b4237a10856003a58036ba7491200429b423a718056003c085a6b93274100429a4237b01856003c0b5a68972341003a58036ab79412003c085a69b37241003a5a0368b4971200366153974ab208003ba789b612034500429042318a7b56003ea5931b870426003ba789b162304500350b541967823a0041a149386b527000395ba196407823003ba689b02371450041ab493681257000407629a81534b0003ba289b16730450038906253a1874b0041a149368b257000395ba19460872300429a4231807b56003c0b5a62378941003ba689b20317450041ab493861527000407529a81634b0003ba289b6170345003890625a31784b003ba389b0267145003704b17a329568003950a1946b8723003ba389b2061745003891625a30784b003f5046723b98a1003c075a623b8941003ea7931b850426003d58479103a6b2003704b173a25968003950a1964b78230038916253a0874b00350754196b823a0033a9b862057134003ba189b37026450035095418b2763a003a58036947ab12003ba089b371264500370ab174953268003705b1749a3268003a57036948ab12003704b175923a680035085412b6793a0032b7913068a254003956a197b80423003f524670983ba1003950a1978b642300344a683b927105003ba789b3021645003709b174a35268003958a190467b23003ba189b32076450038936258071a4b003f594670238ba1003c085a67239b41003ea09317b84526003d5a47981063b2003705b1743a9268003957a190648b2300389862513a704b0035085417962b3a0033a7b869201534003954a190876b23003957a190846b2300344b683a917205003a5403698a7b12003c025a67893b41003a570369a84b1200366a539b712408003ba789b312064500350b541897263a00395ba197608423003ba289b31706450038906258317a4b003704b175329a68003950a1976b84230038916258307a4b00350754189b263a0033a9b867251034003f584670923ba100395ba197806423003958a197b60423003449683b27a105003a580369a74b12003c085a67932b41003a5a0369847b12003661539b7a2408003ba089b321764500370ab174359268003f524670389ba1003ea89317b04526003d5047981a63b2003954a190678b23003c035a67289b41003ba289b307164500389a625138704b0035065417982b3a003956a190487b230038936251a7804b003703b174a952680033a0b869271534003709b17453a268003a5403697a8b1200350b541827963a003709b175432a680032b691307a8254003958a190764b23003449683ab71205003509541872b63a003956a19708b4230038936258170a4b003703b175492a680033a2b867915034003958a19706b423003449683ba72105003a5a0369748b12003667539ba214080035095417826b3a003956a190784b23003893625187a04b003703b17459a2680033a2b869710534003508541276b93a0032b79130a86254003447683ba921050035085417269b3a0033a7b86910253400344b683a71920500366a539b21740800350754182b963a0033a9b8671520340032b7913a082654003447683ab912050033a7b8619052340032ba9130768254 = true} := ⟨(), by decide +kernel⟩
private def L1_3_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 3) 0x464a59b8762103004e2179a6b34058004a0642781a59b3004e2176a9b34058004a0648721a59b3004b08ab46937215004b08a64b93721500459025867a134b00464a59b8672103004e217ba39640580049b3174a692850004e2173ab9640580049b31a47692850004b08a943b67215004b08a349b672150044b489510637a2004e2179a63b4058004a064278a159b3004e217ba36940580049b3174a962850004d428b750a9613004cb72a09843615004a06417a8259b30049b31649a72850004864905ab173820047b15609a24738004e2176a93b4058004a064872a159b3004e2173ab6940580049b31a47962850004d42857b0a9613004cb7290a843615004a064a718259b30049b31946a728500048649a50b173820047b15906a24738004b08ab46397215004b08a64b3972150045902586a7134b004b08a9436b7215004b08a3496b72150044b489516037a2004a06417a2859b30049b316497a2850004864905a1b73820047b156092a4738004a064a712859b30049b319467a28500048649a501b73820047b159062a473800464a57b6982103004590278a56134b00464a56b79821030044b480569137a20045902a8756134b0044b486509137a2004313a8072b9456 = true} := ⟨(), by decide +kernel⟩
private def L1_4_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 4) 0x56194a76280b350055b921580743a600547294136a0b850053ba27096184350052b20756a843910051ab942063875100547294136a0b580053ba27096184530050b96832a541070052b20756a843190051ab94206387150050b96832a54170004f52b70684913a = true} := ⟨(), by decide +kernel⟩
private def L1_5_g0 : {_u : Unit // level T2_g0 128 88 (item T1_g0 92 5) 0x576b94370a2581 = true} := ⟨(), by decide +kernel⟩
theorem dead1_g0 : ∀ i < 6, Dead (item T1_g0 92 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_g0 L1_0_g0.2
  · exact level_ok dead2_g0 L1_1_g0.2
  · exact level_ok dead2_g0 L1_2_g0.2
  · exact level_ok dead2_g0 L1_3_g0.2
  · exact level_ok dead2_g0 L1_4_g0.2
  · exact level_ok dead2_g0 L1_5_g0.2
private def L0_0_g0 : {_u : Unit // level T1_g0 92 6 G0 0x3b86451029a370004ba91024876350005ba98702634150003b86102459a370004ba92481076350003b10286459a370002a4263508b9710001ba65189723400000ba9841057236 = true} := ⟨(), by decide +kernel⟩
theorem dead_g0 : Dead G0 := level_ok dead1_g0 L0_0_g0.2
def T1_g1a : ℕ := 0x8506101b0c1a030800028810b06801c0589050ac086225404814145108070c6803012482242122068061b00013009405801305290419000000070019016032a021700000000001c00b00db0015
def T2_g1a : ℕ := 0xe008485024450c20707407030c0000000002111821300d408909a8010a0000008304242421601030aa2237030c0000000002a119016008c0320e28010a0000000004412811240620391238010b000000000e0151040c2c02226148010c000000a0240b1421050a10920537030c00082c6204061440850700231a46050c00000060152048c4502900a25817030b000a0283051038025120c0926306050c00000028120c1a40c80460150967030a000a107042222090860640152c46050c0000006811841110e004902308b7030b000000a0299082180c5401249097030c00000000024113010309502901b8010a000000c029808508252a002a9307030c0000000004142581600c40430f08010b00000040624420a18806801d12c7030b000000a0498050616009400d11c7030c0000000002641a01410c80520718010a000000a504421c01140b004905a7030c0000000006095044a04422127208010b000000000a404411600cc016c448010c9018607401841281120540491c25070c000a2870044828224121410920e6050cc05a4098082281820612405488c5070c000c80b0084483080b4422229126050c00000091082258220a0520071627030c000a0842840618210908c05a02b6050c000c089806025244c04113015506050c000c828418282811840e00989906050c000000a1260151038026020c2517030c000000c0492050130619014811c7030c00000000082841820c10a0c91588010ca029207004221881121050c610b5060c8488145404902190c20700451525060c68051044442140a24810908c4385051bc04640508490421302281230e085051c0008606805402441940c20498c86040c0004442411601060c805203424c6031bc5080642429020511404c01a0355060c00058043240c3011501281067406040be049408308035083801241129885060c88480a51820c10506804603408d5060cc028a442824223012209200b0635060c64049042440921812808a04c50a5051ba806105044a244832020a205e015060cc8090282180c508218089068a485051c82254042132018810307002c9245051c000c04a08980841830146111d206040ca2088460834021120611400d6445051c00068044840622410c0c40155246031b000a028446185402600d00493446040c00046140c24823012808901a0aa6040b0009106201421240e003102a1296031c0008065024494242420a20134926040c8908034813012141180450310535051c00044422411110c0940610072856031b000a029205023082c11901443146040c0000009604062221030c201a3827020c00042228421210608a06c0434076040b000d003401811181060ca0323036040c000a8884282140321118100d9056040c0000006013441030a104901540d7020b0008034422221060cc092025a066040ca206044212822502091220b022c5051c0004222822502211600a40383286031b0009015803021441300a1068d206031c00000050828422808a04c01902e7011b0008094883042481a010a0381496031c000000c026044884604111426227011c000e008e080c48820910a0589186040c0008146485044112121500b0c306040c0005103022411811441280c81526031b000a026043402902211280646226031c000000b018604212a003202c0637020c0008424032d022820611208ae026040c0000006045024c04304091a16117020b0008a043040528412106802612c6031c0000006103402a020a2050627027011b000000c806502811820e008c0ca7020c000c029208482411420c4070a446031c0000005404823021811281145187011b000000e004222a01210640385287011c000000c502061120c202301c2927020c0009045403021a008a0430165226031c00000044226015010c0c80292587011b00085060134021220c1340916186040c0000004a24483402120c10461437020b000c118425204c040c3400646426040c00000060240c2841060640530a67020b000c406011481110c60890612516040c0006202c021820318806800d60a6031b0008a04122222141300610584386031c0000003012501841221180341137011a0009405a044130211407004c1496040c0000002891210b006202c0130657020a000a425081901411240680545c06040c0006404823202902091c00a42866031b0000001810c40b008a06800d1987011900090884240a2231811241121866040c0000004603012b00490230151257020b000000a04898821608340212e027020c00000000021a11408606400d1078000a000e009208898440e003102a8326040c00000020c14412a0920340072467020a0000004242141841700490466447020b0000000001861600d004a04515180009000cc032028125020c1880922a46040c0004c04122a01841300980512946031b0000006405011441320c10583c07020b000e0038022821410a05800d2496031c00000024820512811409800e0ac7011a000000a0180c46128810901a08d7020c0000006014062121030890620177011b000000c80a4082180c119043c057020c0000000006241110920540381708000b0009405043022c0230209111f006031c0000008c268050141440a0a15907020c0000004302222181a00d00150747011b000000c02b002122090c20266827011c0000006114822842481a00893827020b0000008305103421810580161387020c0000000002281880e401c00b20e8000a0000004193402811901221051437020b000c045404a04112420c80706486031c0000003802412182060230152897011a00000084864041828822310cb087020c0000004902a020a10c0c802908d7011b000000a249405200d006104a0727020c0000004092442181480d002a4687011b00000000060452138025020a3428000b000000c045014483201901425307011c000000000ca084124215004c9448000c00000081c5102822500320070937020c0000000003802182070a804a2688000a000000a0483051010c0d101621c7020c00000050834022221120c1817807011b000000c08a1082264210608381a7020c0000000002061440b005301c3148000a00000000022c1120940510071548000a0000008a042422221416100e03c7020c0000005102300c10520190070957011b0000000004132481090980252898000b0000000004442822241840994a48000b0000008094c030805804602c0ca7011c0000000009045012241120cc5068000c0000009045083401301030c13c07001c
private def R0_g1a : {_u : Unit // run T2_g1a 128 0 11 = true} := ⟨(), by decide +kernel⟩
private def R1_g1a : {_u : Unit // run T2_g1a 128 11 8 = true} := ⟨(), by decide +kernel⟩
private def R2_g1a : {_u : Unit // run T2_g1a 128 19 4 = true} := ⟨(), by decide +kernel⟩
private def R3_g1a : {_u : Unit // run T2_g1a 128 23 7 = true} := ⟨(), by decide +kernel⟩
private def R4_g1a : {_u : Unit // run T2_g1a 128 30 4 = true} := ⟨(), by decide +kernel⟩
private def R5_g1a : {_u : Unit // run T2_g1a 128 34 3 = true} := ⟨(), by decide +kernel⟩
private def R6_g1a : {_u : Unit // run T2_g1a 128 37 3 = true} := ⟨(), by decide +kernel⟩
private def R7_g1a : {_u : Unit // run T2_g1a 128 40 7 = true} := ⟨(), by decide +kernel⟩
private def R8_g1a : {_u : Unit // run T2_g1a 128 47 3 = true} := ⟨(), by decide +kernel⟩
private def R9_g1a : {_u : Unit // run T2_g1a 128 50 5 = true} := ⟨(), by decide +kernel⟩
private def R10_g1a : {_u : Unit // run T2_g1a 128 55 2 = true} := ⟨(), by decide +kernel⟩
private def R11_g1a : {_u : Unit // run T2_g1a 128 57 5 = true} := ⟨(), by decide +kernel⟩
private def R12_g1a : {_u : Unit // run T2_g1a 128 62 3 = true} := ⟨(), by decide +kernel⟩
private def R13_g1a : {_u : Unit // run T2_g1a 128 65 2 = true} := ⟨(), by decide +kernel⟩
private def R14_g1a : {_u : Unit // run T2_g1a 128 67 3 = true} := ⟨(), by decide +kernel⟩
private def R15_g1a : {_u : Unit // run T2_g1a 128 70 4 = true} := ⟨(), by decide +kernel⟩
private def R16_g1a : {_u : Unit // run T2_g1a 128 74 2 = true} := ⟨(), by decide +kernel⟩
private def R17_g1a : {_u : Unit // run T2_g1a 128 76 3 = true} := ⟨(), by decide +kernel⟩
private def R18_g1a : {_u : Unit // run T2_g1a 128 79 2 = true} := ⟨(), by decide +kernel⟩
private def R19_g1a : {_u : Unit // run T2_g1a 128 81 2 = true} := ⟨(), by decide +kernel⟩
private def R20_g1a : {_u : Unit // run T2_g1a 128 83 5 = true} := ⟨(), by decide +kernel⟩
private def R21_g1a : {_u : Unit // run T2_g1a 128 88 3 = true} := ⟨(), by decide +kernel⟩
private def R22_g1a : {_u : Unit // run T2_g1a 128 91 1 = true} := ⟨(), by decide +kernel⟩
private def R23_g1a : {_u : Unit // run T2_g1a 128 92 2 = true} := ⟨(), by decide +kernel⟩
private def R24_g1a : {_u : Unit // run T2_g1a 128 94 3 = true} := ⟨(), by decide +kernel⟩
private def R25_g1a : {_u : Unit // run T2_g1a 128 97 1 = true} := ⟨(), by decide +kernel⟩
private def R26_g1a : {_u : Unit // run T2_g1a 128 98 2 = true} := ⟨(), by decide +kernel⟩
private def R27_g1a : {_u : Unit // run T2_g1a 128 100 1 = true} := ⟨(), by decide +kernel⟩
private def R28_g1a : {_u : Unit // run T2_g1a 128 101 2 = true} := ⟨(), by decide +kernel⟩
private def R29_g1a : {_u : Unit // run T2_g1a 128 103 2 = true} := ⟨(), by decide +kernel⟩
private def R30_g1a : {_u : Unit // run T2_g1a 128 105 2 = true} := ⟨(), by decide +kernel⟩
private def R31_g1a : {_u : Unit // run T2_g1a 128 107 2 = true} := ⟨(), by decide +kernel⟩
private def R32_g1a : {_u : Unit // run T2_g1a 128 109 2 = true} := ⟨(), by decide +kernel⟩
private def R33_g1a : {_u : Unit // run T2_g1a 128 111 1 = true} := ⟨(), by decide +kernel⟩
private def R34_g1a : {_u : Unit // run T2_g1a 128 112 2 = true} := ⟨(), by decide +kernel⟩
private def R35_g1a : {_u : Unit // run T2_g1a 128 114 3 = true} := ⟨(), by decide +kernel⟩
private def R36_g1a : {_u : Unit // run T2_g1a 128 117 1 = true} := ⟨(), by decide +kernel⟩
private def R37_g1a : {_u : Unit // run T2_g1a 128 118 1 = true} := ⟨(), by decide +kernel⟩
private def R38_g1a : {_u : Unit // run T2_g1a 128 119 2 = true} := ⟨(), by decide +kernel⟩
private def R39_g1a : {_u : Unit // run T2_g1a 128 121 1 = true} := ⟨(), by decide +kernel⟩
private def R40_g1a : {_u : Unit // run T2_g1a 128 122 1 = true} := ⟨(), by decide +kernel⟩
private def R41_g1a : {_u : Unit // run T2_g1a 128 123 1 = true} := ⟨(), by decide +kernel⟩
private def R42_g1a : {_u : Unit // run T2_g1a 128 124 1 = true} := ⟨(), by decide +kernel⟩
private def R43_g1a : {_u : Unit // run T2_g1a 128 125 5 = true} := ⟨(), by decide +kernel⟩
private def R44_g1a : {_u : Unit // run T2_g1a 128 130 4 = true} := ⟨(), by decide +kernel⟩
private def R45_g1a : {_u : Unit // run T2_g1a 128 134 3 = true} := ⟨(), by decide +kernel⟩
private def R46_g1a : {_u : Unit // run T2_g1a 128 137 2 = true} := ⟨(), by decide +kernel⟩
private def R47_g1a : {_u : Unit // run T2_g1a 128 139 2 = true} := ⟨(), by decide +kernel⟩
private def R48_g1a : {_u : Unit // run T2_g1a 128 141 5 = true} := ⟨(), by decide +kernel⟩
private def R49_g1a : {_u : Unit // run T2_g1a 128 146 2 = true} := ⟨(), by decide +kernel⟩
theorem dead2_g1a : ∀ i < 148, Dead (item T2_g1a 128 i) := by
  intro i hi
  by_cases h0 : i < 11
  · exact run_ok R0_g1a.2 i (by omega) (by omega)
  by_cases h1 : i < 19
  · exact run_ok R1_g1a.2 i (by omega) (by omega)
  by_cases h2 : i < 23
  · exact run_ok R2_g1a.2 i (by omega) (by omega)
  by_cases h3 : i < 30
  · exact run_ok R3_g1a.2 i (by omega) (by omega)
  by_cases h4 : i < 34
  · exact run_ok R4_g1a.2 i (by omega) (by omega)
  by_cases h5 : i < 37
  · exact run_ok R5_g1a.2 i (by omega) (by omega)
  by_cases h6 : i < 40
  · exact run_ok R6_g1a.2 i (by omega) (by omega)
  by_cases h7 : i < 47
  · exact run_ok R7_g1a.2 i (by omega) (by omega)
  by_cases h8 : i < 50
  · exact run_ok R8_g1a.2 i (by omega) (by omega)
  by_cases h9 : i < 55
  · exact run_ok R9_g1a.2 i (by omega) (by omega)
  by_cases h10 : i < 57
  · exact run_ok R10_g1a.2 i (by omega) (by omega)
  by_cases h11 : i < 62
  · exact run_ok R11_g1a.2 i (by omega) (by omega)
  by_cases h12 : i < 65
  · exact run_ok R12_g1a.2 i (by omega) (by omega)
  by_cases h13 : i < 67
  · exact run_ok R13_g1a.2 i (by omega) (by omega)
  by_cases h14 : i < 70
  · exact run_ok R14_g1a.2 i (by omega) (by omega)
  by_cases h15 : i < 74
  · exact run_ok R15_g1a.2 i (by omega) (by omega)
  by_cases h16 : i < 76
  · exact run_ok R16_g1a.2 i (by omega) (by omega)
  by_cases h17 : i < 79
  · exact run_ok R17_g1a.2 i (by omega) (by omega)
  by_cases h18 : i < 81
  · exact run_ok R18_g1a.2 i (by omega) (by omega)
  by_cases h19 : i < 83
  · exact run_ok R19_g1a.2 i (by omega) (by omega)
  by_cases h20 : i < 88
  · exact run_ok R20_g1a.2 i (by omega) (by omega)
  by_cases h21 : i < 91
  · exact run_ok R21_g1a.2 i (by omega) (by omega)
  by_cases h22 : i < 92
  · exact run_ok R22_g1a.2 i (by omega) (by omega)
  by_cases h23 : i < 94
  · exact run_ok R23_g1a.2 i (by omega) (by omega)
  by_cases h24 : i < 97
  · exact run_ok R24_g1a.2 i (by omega) (by omega)
  by_cases h25 : i < 98
  · exact run_ok R25_g1a.2 i (by omega) (by omega)
  by_cases h26 : i < 100
  · exact run_ok R26_g1a.2 i (by omega) (by omega)
  by_cases h27 : i < 101
  · exact run_ok R27_g1a.2 i (by omega) (by omega)
  by_cases h28 : i < 103
  · exact run_ok R28_g1a.2 i (by omega) (by omega)
  by_cases h29 : i < 105
  · exact run_ok R29_g1a.2 i (by omega) (by omega)
  by_cases h30 : i < 107
  · exact run_ok R30_g1a.2 i (by omega) (by omega)
  by_cases h31 : i < 109
  · exact run_ok R31_g1a.2 i (by omega) (by omega)
  by_cases h32 : i < 111
  · exact run_ok R32_g1a.2 i (by omega) (by omega)
  by_cases h33 : i < 112
  · exact run_ok R33_g1a.2 i (by omega) (by omega)
  by_cases h34 : i < 114
  · exact run_ok R34_g1a.2 i (by omega) (by omega)
  by_cases h35 : i < 117
  · exact run_ok R35_g1a.2 i (by omega) (by omega)
  by_cases h36 : i < 118
  · exact run_ok R36_g1a.2 i (by omega) (by omega)
  by_cases h37 : i < 119
  · exact run_ok R37_g1a.2 i (by omega) (by omega)
  by_cases h38 : i < 121
  · exact run_ok R38_g1a.2 i (by omega) (by omega)
  by_cases h39 : i < 122
  · exact run_ok R39_g1a.2 i (by omega) (by omega)
  by_cases h40 : i < 123
  · exact run_ok R40_g1a.2 i (by omega) (by omega)
  by_cases h41 : i < 124
  · exact run_ok R41_g1a.2 i (by omega) (by omega)
  by_cases h42 : i < 125
  · exact run_ok R42_g1a.2 i (by omega) (by omega)
  by_cases h43 : i < 130
  · exact run_ok R43_g1a.2 i (by omega) (by omega)
  by_cases h44 : i < 134
  · exact run_ok R44_g1a.2 i (by omega) (by omega)
  by_cases h45 : i < 137
  · exact run_ok R45_g1a.2 i (by omega) (by omega)
  by_cases h46 : i < 139
  · exact run_ok R46_g1a.2 i (by omega) (by omega)
  by_cases h47 : i < 141
  · exact run_ok R47_g1a.2 i (by omega) (by omega)
  by_cases h48 : i < 146
  · exact run_ok R48_g1a.2 i (by omega) (by omega)
  exact run_ok R49_g1a.2 i (by omega) (by omega)
private def L1_0_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 0) 0x3a2b45106789 = true} := ⟨(), by decide +kernel⟩
private def L1_1_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 1) 0xda86b39715204000cba80275341690004b521a6938470000da8b362015974000cba0281634759000b6705ab921834000ab15243a860790003b03416a2895700020b895a76421300092807694b5a310008ba57068231940006b7086942a1350007ba95306471820006086b7942a1350005b958a12036740004b521a47386900003b034195286a700020b8952164a730001597360a8b4120001736590a8b412 = true} := ⟨(), by decide +kernel⟩
private def L1_2_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 2) 0x3f3ab089512476003a304579268a1b0039b04a87329156003a304279568a1b0039b04387a29156002014895a6b7023002014865a9b7023001fba9738140562003fab3087516492003e403b9a286157003e40329ab86157003db02179a65348003cb578136924a0003bb54a20367189003821b35470869a0037b8264a7953100036b7098a2415360035ba6231785409003cb576138924a0003bb54320a67189003821b75430869a0037b8274a6953100036b7028a9415360035ba6731285409001d6b53941a2780001e35701a4829b6001cb183a2940567001d6b51943a2780001cb189a2340567001b3082475169ab003cb7581a690432003bb45a2836910700341975b346280a0033ba9786451023001ab6402837591a00190791a524b8360018ba6741830295003a30457126ba980039b04a85326179003821b35970a6480037b826417903a50036b709832465a10035ba623078941500341974b056a8320033ba9482753061003291b20a5836740031b0364287591a0030ba96182703450017ba37214850690016b20589461a370015ba52671980340014105a784329b60013b4a962138705003cb7561a890432003bb45328a6910700341974b356280a0033ba9486751023001ab6432807591a00190792a514b8360018ba6841730295003a30427156ba980039b04385a26179003821b75930a6480037b827416903a50036b702839465a10035ba673028941500341975b046a8320033ba9782453061003291b2075846a30031b0384267591a0030ba92186703450017ba34217850690016b20489561a370015ba51672980340014105478a329b60013b4a162938705002f6a9b47380125002eba7318609524002eba7618309524002d507621894ba3002cba9570623184002ba92781653b40002aba75064281930029b038197246a50028ba9150362847002ba92681753b40002aba74065281930029b037198246a50028ba935016284700271ba4056987230025b5132946a8700027ba16054987230026b01632a784950024ab71508329640023ba06179342580025b5142936a8700024ab78501329640023ba09176342580022a6548713902b0021b3758261a04900201489526b30a700201486529b30a7001fba9736142580001d6b53981a0742001e35701b4869a2001cb183a6947520001d6b51983a0742001cb189a6347520001b30824a51b976001ab6402137a98500190791a324685b0018ba67498352100017ba37264890150016b20583467a910015ba52631940780014105a7b4369820013b4a960135728001ab6432107a98500190792a314685b0018ba68497352100017ba34267890150016b20483567a910015ba5163294078001410547ba369820013b4a1609357280012a92804b675130010b50276a94813001292ab048675130011b724859316a0000fb23105689a470010b50a76294813000fb23605189a47000e7a5902163b84 = true} := ⟨(), by decide +kernel⟩
private def L1_3_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 3) 0x6174910538ba620065689451723b0a005b3705a92b8614006410327a45896b00459a514b607382006170914538ba620065659481723b0a005b3a05792b8614006417320a45896b00459451ab60738200656594812730ba0047541287063ab900656894512730ba0047581247063ab9005b3705a9b28164005b3a0579b281640049379046b281a50069028654a9137b005569054a37128b0069058624a9137b005564059a37128b00565a82b36749010052849b67a012350052869b47a012350050398412706ab5006410327a54869b00459a514b067832006417320a54869b00459451ab0678320047541287603ba90047581247603ba900493790462b8a150042a5634807192b0042a4635807192b0040b2516740938a00672b18a4937605004b3640817295ba00672b18a4397065004b3940187265ba00709365b27a018400533618a4057b92004b364081279b5a004b394018276b5a006d42619a508b3700434a75b028931600637a5904136b28006b73286ba91504006376594013ab28006e15a607284b39004e2731a4b950680068a52941b86703004c5a327016984b00637a59043162b80068a629148b50730066b9304257681a006417320845a96b004ab78205a934160068a62914b85703004c59320716a84b006b73286b9a1054006ab3875104296a006376594031a2b80068a529418b60730066b6302457981a00641a328045796b004ab38250a9741600716a849b72530100590b835a7614290069058621a9437b0057b71834569a020069048612a9537b0057b91843567a020052849b61a0723500709b65307a2184006fb2a1698074530052879b16a042350051b150a2647839006e15a6078243b9004e2731a49b5608004c5a327061948b006417320854a69b004ab782059a3146004c59320761a48b006ab3875140269a00641a328054769b004ab382509a71460042a5634107892b006d49612850ab37006cb56a817043920042a8631407592b0041b7860925143a00672a18b4937605004b3840617295ba00672a18b4397065004b3140987265ba00709b65327a018400533a1864057b92004b384061279b5a004b314098276b5a006d49612a508b3700434b75a028931600637059a4136b28006b76283ba91504006374596013ab28006e10a657284b39004e2a3174b950680068a42951b86703004c5732a016984b00637059a43162b80068a129648b50730066b4309257681a006410327845a96b004ab08275a934160068a12964b85703004c50329716a84b006b76283b9a1054006ab5873104296a006374596031a2b80068a429518b60730066b2306457981a00641832a045796b004ab58230a9741600716984ab72530100590583ba7614290069028651a9437b0057b31874569a020069018642a9537b0057b41893567a020052869b41a0723500709365b07a2184006fb6a1298074530052819b76a042350051ba5012647839006e10a6578243b9004e2a31749b5608004c5732a061948b006410327854a69b004ab082759a3146004c50329761a48b006ab5873140269a00641832a054769b004ab582309a71460042a4635107892b006d42619850ab37006cb86a517043920042a1638407592b0041b0867925143a0068a129658b4073005c3218b905647a0068a629158b4073005c3b182905647a006219b730246a58004c59320a61748b004c50329a61748b0048835a27b49610006b762831a9b504005f146570ab38290065659483721b0a005eb6389204a7150065619438725b0a005eba38290467150047541283607ba9006ab5873240169a0047571238604ba90046b8a316527490006b732861a9b504005f176540ab38290065689453721b0a005eb9386204a7150065639418725b0a005eb238a90467150047581243607ba9006ab3875240169a0047531278604ba90046b1a386527490006376594a130b28006374596a130b28005db952a71463080068a42956b81703005c36189b50274a005b3705a82b961400672a18b79346050066b4309657281a005b39058ab27164005ab621a34587900068a52946b81703005c39186b50274a005b3a05782b961400672b18a79346050066b9304657281a005b38059ab27164005aba2163458790006219b7364205a800656194352780ba005eba382640917500656394152780ba005eb238a640917500617591b4380a6200617b9154380a620060b4210693758a00493790482b6a15004b394016278b5a00641a328754069b004ab382579a0146004b314096278b5a00641832a754069b004ab582379a014600459b517406a83200459751b406a8320044b293076458a10068a12965b84703005c3218b950674a0068a62915b84703005c3b182950674a006219b7304265a8004c59320a16784b004c50329a16784b0048835a274b9160006b7628319ab054005f146570ba328900656594832710ba005eb6389240a17500656194382750ba005eba38294061750047541283067ab9006ab5873204196a0047571238064ab90046b8a316257940006b7328619ab054005f176540ba328900656894532710ba005eb9386240a17500656394182750ba005eb238a94061750047581243067ab9006ab3875204196a0047531278064ab90046b1a38625794000565a82b46739010069048615a9237b0057b91847563a020069018645a9237b0057b41897563a0200556a051437928b00556105a437928b0054b704516983a2006376594a3102b8006374596a3102b8005db952a74160380068a429568b1073005c36189b05247a005b3705a8b2916400672a18b73940650066b2306957481a005b39058a2b7614005ab621a35489700068a529468b1073005c39186b05247a005b3a0578b2916400672b18a73940650066b6302957481a005b38059a2b7614005aba2163548970006219b736240a580065619435728b0a005eba38260497150065639415728b0a005eb238a604971500617591b0384a6200617b9150384a620060b4210639785a0049379048b261a5004b3940167285ba00641a328745096b004ab38257a90416004b3140967285ba00641832a745096b004ab58237a9041600459b517460a38200459751b460a3820044b29307465a8100637059a6134b28005db6527914a30800637a5906134b28005db7526914a308005f146573ab0829005f176543ab0829005db952a6147308004e2731a5b94068004e2a3175b94068004d83ab70264951006216b7094235a8005c36189250b74a004c5732a916084b0048895a734b216000637059a63142b8005db6527941a038006210b769243a58006174910b385a620060b6217493058a005c3218b605947a005eb9386a042715005b390587b2a164005ab621a845379000459a514760b382004b3840697215ba004ab08273a954160049369087b241a50044b59372460a81006210b7694235a8005c39186250b74a004c5a327916084b0048875a934b216000637a59063142b8005db7526941a038006216b709243a58006170914b385a620060b6217439085a005c3b182605947a005eb6389a042715005b380597b2a164005aba216845379000459451a760b382004b3640897215ba004ab78203a954160049389067b241a50044b79352460a81005c3218b650974a005c3b182650974a0048835a294b7160005f146573ba0289005eb6389a4021750047571234068ab90046b8a317256940005f176543ba0289005eb9386a4021750047531274068ab90046b1a387256940005db952a6417038005c36189205b47a005b3905872ba614005ab621a8543970005c39186205b47a005b3805972ba614005aba216854397000459b517a60438200459751ba6043820044b29305467a8100590b835176a42900590583b176a4290058b4103a652798005569054137a28b0057b31879564a02005653824a67b9010054b804176953a2005564059137a28b0057b71839564a02005654823a67b9010054b104876953a200556a051937428b00556105a937428b0054b704586913a20050398416702ab500533618a7054b920052879b14a062350051b150a764283900533a1867054b920052819b74a062350051ba50176428390050328469701ab50050368429701ab5004fb4360879a152004e2731a59b4608004e2a31759b4608004d83ab70624591004c5732a961048b0048895a73b4261000459a514706b832004b384069271b5a004ab082739a514600493690872b4a150044b593726408a1004c5a327961048b0048875a93b4261000459451a706b832004b364089271b5a004ab782039a514600493890672b4a150044b793526408a10048835a29b476100047571234608ba90046b8a3175264900047531274608ba90046b1a38752649000459b517a06483200459751ba0648320044b293056478a10040b2516940738a00434a75b92803160042a8631507492b0041b7860125943a00434b75a92803160042a1638507492b0041b0867125943a0040b7519240638a0040b9517240638a = true} := ⟨(), by decide +kernel⟩
private def L1_4_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 4) 0x7a9ba3540768210075071852a493b6007cb89134a7026500796b387904251a007a1ba3640758290075671892a453b0007b89b26451a7300075671493a852b00075071453a892b60073a8935614072b007a5ba3940718260076ba2410563789007793457a60b812007a1ba39407582600763a241056b7890075971463a802b50075071463a892b5007429107ab63548007a5ba3640718290075571892a463b0007a6ba3540798210075971852a403b6007c089134a7b26500797b382904a5160075571493a862b00075971453a802b6007ba9b264518730007358930614b72a007a6ba3140798250075971862a403b5007a9ba31407682500761a243056978b00769a243056178b007793407865ba120075071862a493b50074291675b03a480075571802a463b9007773459a60281b0076ba24905637810074891625b07a4300761a24b056978300769a24b05617830074291685b03a4700797b386904a5120079ab3869047512007821a59b7604830077734098652a1b00763a249056b7810075671802a453b90074791625b08a430075571403a862b900735893a614b7200075671403a852b9007479102ab68543007489102ab67543007429108ab635470073b893a61457200072230851749a6b = true} := ⟨(), by decide +kernel⟩
private def L1_5_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 5) 0x8d529ab4761830008c9413a70826b5008bb1426098a537008c94a3170826b5008bb1624098a537008439a01468b72500843910a468b7250083ba1905876234008c9413a86720b5008bb1426850a937008a237615ba48090089ba95316420870082ba9018753642008165ba930427180080ba7234106895008c94a3186720b5008bb1624850a937008a23761a854b090089ba35916420870082ba10987536420081659ab30427180080ba327410689500883b0a471625890087b249815306a70087b289415306a700866a971320b5480085ba6793510824008439a01874b62500843910a874b6250083ba19072568340082ba9015683742008165ba947320180080ba72308461950082ba10956837420081659ab47320180080ba3270846195007f258b71a36094007eb4631825a709007eb4136825a709007d41875a0b6932 = true} := ⟨(), by decide +kernel⟩
private def L1_6_g1a : {_u : Unit // level T2_g1a 128 148 (item T1_g1a 92 6) 0x93547398102b6a0092ba9513026847008fb79a182436050091b4a2908376510090ba2316809475008fb79a81643205008e6751248b039a = true} := ⟨(), by decide +kernel⟩
theorem dead1_g1a : ∀ i < 7, Dead (item T1_g1a 92 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_g1a L1_0_g1a.2
  · exact level_ok dead2_g1a L1_1_g1a.2
  · exact level_ok dead2_g1a L1_2_g1a.2
  · exact level_ok dead2_g1a L1_3_g1a.2
  · exact level_ok dead2_g1a L1_4_g1a.2
  · exact level_ok dead2_g1a L1_5_g1a.2
  · exact level_ok dead2_g1a L1_6_g1a.2
private def L0_0_g1a : {_u : Unit // level T1_g1a 92 7 G1a 0x4073b95162a840005ba79108253460006ba98134250760004079513b62a840005ba10879253460004951073b62a840003b6308a7459120002ba95872304610001ba98730264150000ba9876514302 = true} := ⟨(), by decide +kernel⟩
theorem dead_g1a : Dead G1a := level_ok dead1_g1a L0_0_g1a.2
def T1_g1b : ℕ := 0x41422c1440860610858060b0000001920c10a401c0899040900058422404601300d0348060b8224603202900a40290317071c0003011a00640320292248051a0000000c10a404c0160079031800088150121104702a0a18060c0000002232141280e00389040a0000000000e804501a046a02080000002911050680431219040a0008906053402822282308060c0004213010940890432118051b0000001210940620380269031900000000005402c013019a01170000000001c106401a046a02090000004642111c004a0439040b00091048830116010610a8051c0000002811140520382309031a0000000000b004501a052a0118
def T2_g1b : ℕ := 0xa209047004221881700291266050c00000092080550831018606401c3446050c0000004913012181300490230160556050b000000c04a2068021520a18404c2646050c0000000004192812141411300520b17030b0000000004192212141410830320957030b00000000000014411208702a01c06680109000000000a2095080c6400c20498617030c0000000000003410910620540290c38010ac806043102882422211c0092085aa04071c000a8091186080c40a21818802984a5060c00092081850440930320c18804a1685060cd008a04813801411221180c80941864071c000c018c86085804424242a00944915060c00000094046032018c0c20540493506040c000c2080c6805024484051140c66145060c00000080942830828308c04601a84a6040c000c204483602881180a402900e82a5060c000000d08a80822604302248211a216040c0009015404823102881840e00919885051c000000c029098c0814620580411e046040c000000c82a046105204442602097086040c0008826804033021a00c80910460965051c0000009114903400c105404a0322706040c00000060848138010a0c809402d09a6040b00000068050241140c20704a0324c26040b0000009048884842822240d101c1866040c000c80a046084604063022412306815051c00000071040a20c1441281030891c86040b000c04a0288884183010a0830629125051c0000003012c019014212406105814c6031a00000080c48828511804603402a14c6040c000000000c088446025014142a44457020c0000008055802811090e0086051c816031c000000c1088a68044140c1180297086040c0000005802a021414409808500e0a66031b0000008814822031410f008c0252896040c00000000050332020918804a01c12c7020b000000a304212051221090a80430a56040c0000004902841c01120a80340190d16031b000000d0080c6044e040904a0385186040c00000000048245042c2181300136907020b000000c0c940830803580308105b026040c00000000030823120609804902c24a7020a000000c4050448141222610a0c240b6040c0000004a02901840c206103402a1a16031b0000000008414123c012204a0078627020c000000a018844142061110450291076031c00000000060140a10d0c20230162137020b000000a0188482881244420c1249056031c00000000081160150426408300d1857020c0000000004612111481121050833097020b0000000009807201481140920319117020c00000000000028224c10a03802309a8000a00000000044129210307004a0264467020b000000c40a809088148034120b08706031c00000000024412408505102300e1157011a000000000c80a047004412482326887020c0000000004882c01140a409101a5907011b00000000050849021417002a01909a7020b0000000000001440c206901c0070d48000900000000051128124822406100720b7020b000000c029017004604144090836816031c0000000002501050c40680430163447011a000000000a028116803012340492437020c0000000000002241a01050460390e48000a0000000008416905024484241604437020c0000000000007101a010c04a02918a8000b000000c82a0892085022210a0078166050c00000090a40620309208c06801942a6050c00000000090451048234202301a9827030c000000000a015211c010c0910433057030c00000000041140c2241900560383147030b00000000083080a4a82481240613287030c00000000000068024422a1420136038010b0000000009088444483801521215607030c00000000000030224408607004b0e28010a00000000000068231026002a0072468010b000000000000c849108602880838c18010c0000000000005012491420850310538010b000000000000a81848824812501c418010c000000000c10a8290842214400b8527020c000000e024c04304052282141507086040c00000000046040c2211420b404512c7020b0000009056083202141c004c0265846040c0000000007804444122412180236247020b00000000085848244434010a0290e87020c000000000d004444292221600d06a07020c0000000000004142811901480e26c08000b000000c409208194142301900a28526040c00000000068040a1811140e800d09a7020b0000008288064423022241050b202b6040c0000000003402902031110690460c57020a0000000005044212481221090b806c7020b000000000a208424a020a1410740697020c0000000000003022811641180231b08000a000000a0882470422208c0450192166040c0000000004214142c418109200e0ac7020b00000000050820a0e20580450131467020b000000000a088b08054222241489217020c00000000000029022218815001d05a8000a0000000008126013502840a20196307020c000000000c28a0294028821104c9187020c0000000000007801050d00860681a28000b00000000050148447022802500e5227020b0000000008416025284c008c05840d7020c0000000000003a011810608a0431918000a0000000004442c221820515002c3607020b0000000009025404142060c50688547020c0000000000003122c020512106830c8000a000000000d8043040a3041210625447020c0000000000004223141811280525118000b00000000000052034129011201c3288000b000000000000830702450409086c038000c00000096088481850120c188112b026040c000c044503421811281140c40499605060c0000008288054212341c008606212c6040c0000008184902422051310c10548136040c0000000009104242920700460195127020c0008828305804062a02121110d80955060c0000009015044412602061a01581c26040c000000c0850422c1880c404a01381c6040c00092084850148830a1c005401912c5060c0000008285104222302061030d201e6040c0000009086015044d0214111032c306040c000000a808224312051241030680a96040c00000000080c411390142070016d107020c000d008904823a014110608504a1985060c000000c109408844412521180310f06040c0000008114942221c01300830582986040c0000000008a24884302901840492e07020c000000b004882501811480c60b08e06040c000000000c116083100d003402a5127020c000000c2854048441220510901c60a6040c000000000a1098484882260120c8457020c0000008418246601140c80a10460786040c00000084480360a5044a01820324526040c00000000091050240c2901441291c87020c000000e009088412500ca02c0194686040c000000000c02a208051a00690345217020c00000000090664050108a06201330a7020c00000000000090858033014208530c8000c000000a506204421280c40610320e86040c000c01a1068050243024222120c7045051c0000006805014284061820d00854986031b00000062240c2141281060e00250b46040b0009088145404843201111060453845051c0000008094422031050c108a0325036031c000000a026804063102490c20233066040c000000d008508248032a01320688a16040c000000c84a1092084810908a02c81a6040c00000064032028421110c0340072466031b000000c01a049408182030a100d8c16031c0000000009406485043102211823227020c0000008125084844224112060437026031c0000000007004854601901091065307020b000000c027004c043020608a0434236031c0000000009105802601420c80459487011c00000000084c8224283080a403122a7020c0000000004812601820c40980520e87011b000000d0060246041140c1a00324a86031c00000000088180c4842821140e82947020c0000000006205101601090a403212c7011b0000000004113212421c00890454437020b00000000062414410908c06801600f7020b00000089042825011406203101ac306031c0000000003402881900c20680450d47011a00000000094051032118805404314a7020c00000000000054049042a2110164548000b000000000c20a049401380a4023a217020c0000000005204413041821090151917011b0000000008214824604112241286307011c0000000008844122181900e00350d27020c00000000000024821513008901a0b88000a000000000a026205103082451a0b107020c0000000004824604093400c10544527011b00000000000068422821210c04920b8000b000000000a086402142031840262c47011c000000000000a0252409204500e8468000c00000000000041a29013010c0511548000b00000000000048c2901600c20a13a08000b0000000008c04823800a80850580997011c000000000000888601340226218b088000c00000000080668230810305403224a7020c00000000000060158010305902c08d8000b000000000c40a109288826011149057020c00000000000029020c1260540290a58000a00000000000042840328219006612a8000b000000000000d003182241410833a08000c0000000000005204413800ac0322a18000b000000000000c104824643010386288000c000000b0088184483262008c061c286040c000000000c0198028313008c0490d17020c0000000000008424113410a405804d8000c0000008885404812c41220700498c26040c000000000a409045483100a20451707020c00000000061048a4242421410164237020b0000000009088057004902501321547020c00000000000064110a0c40700250c38000b00000080c4502822441150380264946040c0000000008218127012442280c120b7020c00000000054228225006803400b0c67020b00000000086462020a1140850381267020c0000000000004262141090c401a2078000b0000000006085a04443021090135147020b000000000c0484850120c0a10170657020c0000000009084242822090d80a188c7020c000000000000890608501344222b028000c0000000000004c022119408a0266848000b000000000000b004142c02290327208000c000c208036805024050c20580266125041c00080360444a3082a0250144061ac05050c00084280c6014242441050890310875041c000000c02a2084448430403800790c6021c000000c10a084894601300a20257206030c0000008054092902441c01030610536021c00000000098084452021414110a1d07001c000c01a089208467002502050a2a905050c0000008606404242a012104701a1706030c000000c086205024110c40a80725246030c00000082852440a2481821090949186030c0000000008c064048c1500490264437010c000000a20908890806441184132b016030c000c24a1090188250220605102a84a5050c000000c105444883100940520294136030c000000000e001140c60b00580138347010c00080a7002060c208904c03801312a5041c000a409088318064222090c801cc885050c000c0192051046040a2110a80266245041c000000a089014223042901881507016021c00000091062028824120607204cac06030c0008186085011280c209106100d20b5041c000000c4092050240c2411881147806021c000000d00a086043102811280623066021c000000000e009208148035020c8ca07001c000000a209014823402142090612076021c000000a038304822281240610194256030c00090188484281862040c2051148265041c000000a208888508035042c01a0c826021c000000a10884860809620502246b016030c00000089084444130107002500b0c36021c000000000a029108a080c441034a507001c000000000c088d06405204810164647010c000000a404a021412404603102a8a46021c000000000c1060844442218108640b7001c000000c0488182263015001a0159906030c000000c80a028444521140b0019a186030c000000c048416204032c81500465606030c00000082152040c22610a0890700e86030c00000042120920618204a0450325036021b0000008144524283102a00980618316030c0000009045103022811610c20a89886030c0000000003102821a414102a01614a7010a0000009088304c820a11405102921c6030c0000005104843022811440a80921c86021b000000b0040c2902420a804901a30c6021c0000000004844622901030c800e1927010b000000a026084212a02441110892156021c0000000002882421a008605104c0e17001a00000090848241824822208904680e6021c000000000c209844824092240544457010c000000e005024844411240a80706306021c0000000009048424832120c402c2267010c00000000041828218812206800740e7001b00000000046041a34020c0890540e87010b000000000c029094112421060a10877010c00000000050148243024811a08c4687010b000000901540484206182128034b046021c0000000005202030c20b00690164267010b0000008a04c042130108a0490150936021c0000000002902031820c40510290a57001a00000000080c640482421224115c447010c0000000006043202820e00520493487001b00000000080c4423092120c80a201e7010c000000000d108443021a002501c3057010c00000000060232020510a0c801c2897001b0000000008445043202c010a0511617001c0000000008c04604052031890580537010c0000000009014844614183401227047010c000000000c40a2280918109208c9c07010c0000000006084413400c202a01c14c7001b000000000c805104483012302066417001c000000000c0291088425022120aa817001c0000000009084282140d008c01341a7001c000000000a0362010608a06405242a7010c000000000c0530120615009402c14c7010c0000000004212181881050830516097001b00000000084280941828818202c06a7001c000000000d004814544222482066097010c00000000085048121a1901090344517010c0000000009904414242180540326117010c00000000042440928414104c0161157001b000000000c08841501320190106b087001c00000000082164058041240c043d017001c
private def R0_g1b : {_u : Unit // run T2_g1b 140 0 21 = true} := ⟨(), by decide +kernel⟩
private def R1_g1b : {_u : Unit // run T2_g1b 140 21 12 = true} := ⟨(), by decide +kernel⟩
private def R2_g1b : {_u : Unit // run T2_g1b 140 33 8 = true} := ⟨(), by decide +kernel⟩
private def R3_g1b : {_u : Unit // run T2_g1b 140 41 9 = true} := ⟨(), by decide +kernel⟩
private def R4_g1b : {_u : Unit // run T2_g1b 140 50 7 = true} := ⟨(), by decide +kernel⟩
private def R5_g1b : {_u : Unit // run T2_g1b 140 57 6 = true} := ⟨(), by decide +kernel⟩
private def R6_g1b : {_u : Unit // run T2_g1b 140 63 4 = true} := ⟨(), by decide +kernel⟩
private def R7_g1b : {_u : Unit // run T2_g1b 140 67 6 = true} := ⟨(), by decide +kernel⟩
private def R8_g1b : {_u : Unit // run T2_g1b 140 73 8 = true} := ⟨(), by decide +kernel⟩
private def R9_g1b : {_u : Unit // run T2_g1b 140 81 3 = true} := ⟨(), by decide +kernel⟩
private def R10_g1b : {_u : Unit // run T2_g1b 140 84 11 = true} := ⟨(), by decide +kernel⟩
private def R11_g1b : {_u : Unit // run T2_g1b 140 95 8 = true} := ⟨(), by decide +kernel⟩
private def R12_g1b : {_u : Unit // run T2_g1b 140 103 14 = true} := ⟨(), by decide +kernel⟩
private def R13_g1b : {_u : Unit // run T2_g1b 140 117 8 = true} := ⟨(), by decide +kernel⟩
private def R14_g1b : {_u : Unit // run T2_g1b 140 125 4 = true} := ⟨(), by decide +kernel⟩
private def R15_g1b : {_u : Unit // run T2_g1b 140 129 5 = true} := ⟨(), by decide +kernel⟩
private def R16_g1b : {_u : Unit // run T2_g1b 140 134 4 = true} := ⟨(), by decide +kernel⟩
private def R17_g1b : {_u : Unit // run T2_g1b 140 138 3 = true} := ⟨(), by decide +kernel⟩
private def R18_g1b : {_u : Unit // run T2_g1b 140 141 1 = true} := ⟨(), by decide +kernel⟩
private def R19_g1b : {_u : Unit // run T2_g1b 140 142 2 = true} := ⟨(), by decide +kernel⟩
private def R20_g1b : {_u : Unit // run T2_g1b 140 144 3 = true} := ⟨(), by decide +kernel⟩
private def R21_g1b : {_u : Unit // run T2_g1b 140 147 1 = true} := ⟨(), by decide +kernel⟩
private def R22_g1b : {_u : Unit // run T2_g1b 140 148 2 = true} := ⟨(), by decide +kernel⟩
private def R23_g1b : {_u : Unit // run T2_g1b 140 150 1 = true} := ⟨(), by decide +kernel⟩
private def R24_g1b : {_u : Unit // run T2_g1b 140 151 5 = true} := ⟨(), by decide +kernel⟩
private def R25_g1b : {_u : Unit // run T2_g1b 140 156 3 = true} := ⟨(), by decide +kernel⟩
private def R26_g1b : {_u : Unit // run T2_g1b 140 159 4 = true} := ⟨(), by decide +kernel⟩
private def R27_g1b : {_u : Unit // run T2_g1b 140 163 4 = true} := ⟨(), by decide +kernel⟩
private def R28_g1b : {_u : Unit // run T2_g1b 140 167 3 = true} := ⟨(), by decide +kernel⟩
private def R29_g1b : {_u : Unit // run T2_g1b 140 170 3 = true} := ⟨(), by decide +kernel⟩
private def R30_g1b : {_u : Unit // run T2_g1b 140 173 2 = true} := ⟨(), by decide +kernel⟩
private def R31_g1b : {_u : Unit // run T2_g1b 140 175 4 = true} := ⟨(), by decide +kernel⟩
private def R32_g1b : {_u : Unit // run T2_g1b 140 179 8 = true} := ⟨(), by decide +kernel⟩
private def R33_g1b : {_u : Unit // run T2_g1b 140 187 11 = true} := ⟨(), by decide +kernel⟩
private def R34_g1b : {_u : Unit // run T2_g1b 140 198 7 = true} := ⟨(), by decide +kernel⟩
private def R35_g1b : {_u : Unit // run T2_g1b 140 205 7 = true} := ⟨(), by decide +kernel⟩
private def R36_g1b : {_u : Unit // run T2_g1b 140 212 7 = true} := ⟨(), by decide +kernel⟩
private def R37_g1b : {_u : Unit // run T2_g1b 140 219 4 = true} := ⟨(), by decide +kernel⟩
private def R38_g1b : {_u : Unit // run T2_g1b 140 223 2 = true} := ⟨(), by decide +kernel⟩
private def R39_g1b : {_u : Unit // run T2_g1b 140 225 1 = true} := ⟨(), by decide +kernel⟩
private def R40_g1b : {_u : Unit // run T2_g1b 140 226 6 = true} := ⟨(), by decide +kernel⟩
private def R41_g1b : {_u : Unit // run T2_g1b 140 232 7 = true} := ⟨(), by decide +kernel⟩
private def R42_g1b : {_u : Unit // run T2_g1b 140 239 6 = true} := ⟨(), by decide +kernel⟩
private def R43_g1b : {_u : Unit // run T2_g1b 140 245 2 = true} := ⟨(), by decide +kernel⟩
private def R44_g1b : {_u : Unit // run T2_g1b 140 247 3 = true} := ⟨(), by decide +kernel⟩
private def R45_g1b : {_u : Unit // run T2_g1b 140 250 5 = true} := ⟨(), by decide +kernel⟩
private def R46_g1b : {_u : Unit // run T2_g1b 140 255 4 = true} := ⟨(), by decide +kernel⟩
private def R47_g1b : {_u : Unit // run T2_g1b 140 259 2 = true} := ⟨(), by decide +kernel⟩
private def R48_g1b : {_u : Unit // run T2_g1b 140 261 4 = true} := ⟨(), by decide +kernel⟩
private def R49_g1b : {_u : Unit // run T2_g1b 140 265 2 = true} := ⟨(), by decide +kernel⟩
private def R50_g1b : {_u : Unit // run T2_g1b 140 267 3 = true} := ⟨(), by decide +kernel⟩
private def R51_g1b : {_u : Unit // run T2_g1b 140 270 2 = true} := ⟨(), by decide +kernel⟩
private def R52_g1b : {_u : Unit // run T2_g1b 140 272 3 = true} := ⟨(), by decide +kernel⟩
private def R53_g1b : {_u : Unit // run T2_g1b 140 275 2 = true} := ⟨(), by decide +kernel⟩
private def R54_g1b : {_u : Unit // run T2_g1b 140 277 3 = true} := ⟨(), by decide +kernel⟩
private def R55_g1b : {_u : Unit // run T2_g1b 140 280 2 = true} := ⟨(), by decide +kernel⟩
private def R56_g1b : {_u : Unit // run T2_g1b 140 282 2 = true} := ⟨(), by decide +kernel⟩
private def R57_g1b : {_u : Unit // run T2_g1b 140 284 1 = true} := ⟨(), by decide +kernel⟩
private def R58_g1b : {_u : Unit // run T2_g1b 140 285 4 = true} := ⟨(), by decide +kernel⟩
private def R59_g1b : {_u : Unit // run T2_g1b 140 289 2 = true} := ⟨(), by decide +kernel⟩
private def R60_g1b : {_u : Unit // run T2_g1b 140 291 1 = true} := ⟨(), by decide +kernel⟩
private def R61_g1b : {_u : Unit // run T2_g1b 140 292 1 = true} := ⟨(), by decide +kernel⟩
private def R62_g1b : {_u : Unit // run T2_g1b 140 293 1 = true} := ⟨(), by decide +kernel⟩
theorem dead2_g1b : ∀ i < 294, Dead (item T2_g1b 140 i) := by
  intro i hi
  by_cases h0 : i < 21
  · exact run_ok R0_g1b.2 i (by omega) (by omega)
  by_cases h1 : i < 33
  · exact run_ok R1_g1b.2 i (by omega) (by omega)
  by_cases h2 : i < 41
  · exact run_ok R2_g1b.2 i (by omega) (by omega)
  by_cases h3 : i < 50
  · exact run_ok R3_g1b.2 i (by omega) (by omega)
  by_cases h4 : i < 57
  · exact run_ok R4_g1b.2 i (by omega) (by omega)
  by_cases h5 : i < 63
  · exact run_ok R5_g1b.2 i (by omega) (by omega)
  by_cases h6 : i < 67
  · exact run_ok R6_g1b.2 i (by omega) (by omega)
  by_cases h7 : i < 73
  · exact run_ok R7_g1b.2 i (by omega) (by omega)
  by_cases h8 : i < 81
  · exact run_ok R8_g1b.2 i (by omega) (by omega)
  by_cases h9 : i < 84
  · exact run_ok R9_g1b.2 i (by omega) (by omega)
  by_cases h10 : i < 95
  · exact run_ok R10_g1b.2 i (by omega) (by omega)
  by_cases h11 : i < 103
  · exact run_ok R11_g1b.2 i (by omega) (by omega)
  by_cases h12 : i < 117
  · exact run_ok R12_g1b.2 i (by omega) (by omega)
  by_cases h13 : i < 125
  · exact run_ok R13_g1b.2 i (by omega) (by omega)
  by_cases h14 : i < 129
  · exact run_ok R14_g1b.2 i (by omega) (by omega)
  by_cases h15 : i < 134
  · exact run_ok R15_g1b.2 i (by omega) (by omega)
  by_cases h16 : i < 138
  · exact run_ok R16_g1b.2 i (by omega) (by omega)
  by_cases h17 : i < 141
  · exact run_ok R17_g1b.2 i (by omega) (by omega)
  by_cases h18 : i < 142
  · exact run_ok R18_g1b.2 i (by omega) (by omega)
  by_cases h19 : i < 144
  · exact run_ok R19_g1b.2 i (by omega) (by omega)
  by_cases h20 : i < 147
  · exact run_ok R20_g1b.2 i (by omega) (by omega)
  by_cases h21 : i < 148
  · exact run_ok R21_g1b.2 i (by omega) (by omega)
  by_cases h22 : i < 150
  · exact run_ok R22_g1b.2 i (by omega) (by omega)
  by_cases h23 : i < 151
  · exact run_ok R23_g1b.2 i (by omega) (by omega)
  by_cases h24 : i < 156
  · exact run_ok R24_g1b.2 i (by omega) (by omega)
  by_cases h25 : i < 159
  · exact run_ok R25_g1b.2 i (by omega) (by omega)
  by_cases h26 : i < 163
  · exact run_ok R26_g1b.2 i (by omega) (by omega)
  by_cases h27 : i < 167
  · exact run_ok R27_g1b.2 i (by omega) (by omega)
  by_cases h28 : i < 170
  · exact run_ok R28_g1b.2 i (by omega) (by omega)
  by_cases h29 : i < 173
  · exact run_ok R29_g1b.2 i (by omega) (by omega)
  by_cases h30 : i < 175
  · exact run_ok R30_g1b.2 i (by omega) (by omega)
  by_cases h31 : i < 179
  · exact run_ok R31_g1b.2 i (by omega) (by omega)
  by_cases h32 : i < 187
  · exact run_ok R32_g1b.2 i (by omega) (by omega)
  by_cases h33 : i < 198
  · exact run_ok R33_g1b.2 i (by omega) (by omega)
  by_cases h34 : i < 205
  · exact run_ok R34_g1b.2 i (by omega) (by omega)
  by_cases h35 : i < 212
  · exact run_ok R35_g1b.2 i (by omega) (by omega)
  by_cases h36 : i < 219
  · exact run_ok R36_g1b.2 i (by omega) (by omega)
  by_cases h37 : i < 223
  · exact run_ok R37_g1b.2 i (by omega) (by omega)
  by_cases h38 : i < 225
  · exact run_ok R38_g1b.2 i (by omega) (by omega)
  by_cases h39 : i < 226
  · exact run_ok R39_g1b.2 i (by omega) (by omega)
  by_cases h40 : i < 232
  · exact run_ok R40_g1b.2 i (by omega) (by omega)
  by_cases h41 : i < 239
  · exact run_ok R41_g1b.2 i (by omega) (by omega)
  by_cases h42 : i < 245
  · exact run_ok R42_g1b.2 i (by omega) (by omega)
  by_cases h43 : i < 247
  · exact run_ok R43_g1b.2 i (by omega) (by omega)
  by_cases h44 : i < 250
  · exact run_ok R44_g1b.2 i (by omega) (by omega)
  by_cases h45 : i < 255
  · exact run_ok R45_g1b.2 i (by omega) (by omega)
  by_cases h46 : i < 259
  · exact run_ok R46_g1b.2 i (by omega) (by omega)
  by_cases h47 : i < 261
  · exact run_ok R47_g1b.2 i (by omega) (by omega)
  by_cases h48 : i < 265
  · exact run_ok R48_g1b.2 i (by omega) (by omega)
  by_cases h49 : i < 267
  · exact run_ok R49_g1b.2 i (by omega) (by omega)
  by_cases h50 : i < 270
  · exact run_ok R50_g1b.2 i (by omega) (by omega)
  by_cases h51 : i < 272
  · exact run_ok R51_g1b.2 i (by omega) (by omega)
  by_cases h52 : i < 275
  · exact run_ok R52_g1b.2 i (by omega) (by omega)
  by_cases h53 : i < 277
  · exact run_ok R53_g1b.2 i (by omega) (by omega)
  by_cases h54 : i < 280
  · exact run_ok R54_g1b.2 i (by omega) (by omega)
  by_cases h55 : i < 282
  · exact run_ok R55_g1b.2 i (by omega) (by omega)
  by_cases h56 : i < 284
  · exact run_ok R56_g1b.2 i (by omega) (by omega)
  by_cases h57 : i < 285
  · exact run_ok R57_g1b.2 i (by omega) (by omega)
  by_cases h58 : i < 289
  · exact run_ok R58_g1b.2 i (by omega) (by omega)
  by_cases h59 : i < 291
  · exact run_ok R59_g1b.2 i (by omega) (by omega)
  by_cases h60 : i < 292
  · exact run_ok R60_g1b.2 i (by omega) (by omega)
  by_cases h61 : i < 293
  · exact run_ok R61_g1b.2 i (by omega) (by omega)
  exact run_ok R62_g1b.2 i (by omega) (by omega)
private def L1_0_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 0) 0x984b0236597a100081ba7930845620008ba17039845620007b1267a8345900006a4908571b2630006a4907581b26300058b542019673a0004251986307ba4000387b1295a63040002b97534a0618200011274096ba53800058b541029673a0004251936807ba4000387b1592a63040002b975a430618200011274690ba53800002349186057ba = true} := ⟨(), by decide +kernel⟩
private def L1_1_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 1) 0x287a9b10248563001f0a9846523b7100287a9510248b63000e5962a487031b000e5963a487021b001684b7356a9102001f0a9b46523871001a63b704921a58002f85360a9b1274001a36b4079215a800260521a489b673000b360a587b214900309382657b0a14002189614b0a375200200193b245678a002b18ba270563940027b03a5168249700260526a489b173001eb6a948210753002b18b327056a940010821b954637a0002f5837069b1a24001bb260915a4873002204b5872169a30030938a657b02140027b03451682a97001a63ba04921758000db52047869a1300200197b245638a00117b014a5893260010821795463ba0002204b9872165a3000db52a47869013001c34765b2189a0001bb268915a4073001a36b5079214a80015b43a07895216000a961802a35b74002189674b0a3152001eb6a748210953000b63045a7b281900303985627b01a40021986b410a3572002db9614a7308250025b586024793a10030398a617b02540019b3a68921470500137a9b130256480019b3a08721496500219867450a31b200287a901b248653001f0a96485237b100200192b345687a002b18b72a0569340027b0315a68294700260524a689b713001eb6a849210573002db96a417302850025b58206479a31002e3782405a9b16002cb48273a056910024b12563408a790023ba5381064297002b81b329056a74001db1720856a493002aa4b1203756980029ba640731529800287a9516248b030027b03459682a170018984a2b1736500017ba593827641000148026b5419a7300201097b845632a0012b4786a092513001db1790456a8230018984526173ba00017ba5134276890001f0a9b47523861001eb6a745210983000a8ba759140623002b81b7230569a4001028159b463a70002b81b9230567a4001db1780256a943001c43765a2189b0001db1790256a8430010281a9b463570002f5836079b12a4001bb261905a4783002aa4b0213759680029ba6704315928001bb268975a4013000f43257b98610a00287a90152486b3000e5964a287013b001a63b40a921578003093856a7b01240027b031546829a7002204b785216a93000db527408691a3003039816a7b05240019b3a98621407500287a96152480b30027b039546821a70018984b2a1735600017ba5839276140001684b7306a9152001a36b50a9214780015b43a018952760019b3a086214975001898452a173b600017ba5139276840000e5961a287043b000db521408697a3000c7b623509814a002db96a4873021500137a93160254b800303982617b0a540019b3a78921460500303981627b05a40019b3a98721406500219861450a37b20025b58203479a6100219865410a3b72002f8532079b16a4001bb260975a4813002aa4b9213750680029ba6409315278001bb267905a4183000f432b7198605a002e378b405a92160014802ab541967300201093b845672a002d9b6241730a85002cb48673a0529100201098b345627a0012b47a65092183002b81ba29056374001db1740856a29300287a9b162485030027b03a59682417001898462b173a500017ba5438276910002b81b92a056734001db1780456a923002aa4b0263759180029ba620731549800287a961b2480530027b0395a6821470018984b261735a00017ba5834276190001f0a9847523b6100260526a789b143001eb6a9452107830025b58a064792310024b12a634085790023ba0243578196001f0a97485236b1001eb6a549210873000a8ba956140273001684b5376a9012000e5964a387012b001f0a964b52378100200192b745683a00117b0a41589236001c347b56218a90001a36b705921a480015b4370a8951260010821597463ab0001bb261985a4703002204b789216a53000db5274a869103000b630a547b21890021896b470a3512001eb6a847210593000a961208a357b400137a931b0254680019b3a78021469500219865470a3b1200148025b64197a300201098b745623a0012b47a68092153001db1740956a2830018984625173ab00017ba5431276980001f0a974b523681001eb6a547210893000a8ba9571402630010281b9a463750001db1720956a483001c437a56218b90001bb267985a4103000f432b7598601a000e5962a187034b001a63ba05921748000db52041869a730019b3a6802147950018984a251736b00017ba5931276480001684b0376a95120015b4310a895726000c7b653209841a00148026b7419a530011b701425893a60013a7941b0253680012b47168092a530011b70241589a36001028179a463b50000e5963a187024b000db52a41869073000c7b643209851a0010281a974635b0000f432075986b1a000e5961a387042b000db5214a869703000c7b623409815a000b3601547b2a89000a8ba257140963 = true} := ⟨(), by decide +kernel⟩
private def L1_2_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 2) 0x3e86237b451a90003e862374b51a90003cb54967031a28003e87236b451a90003e872364b51a90003cb64957031a28004295831420a67b003f240985a1b376004291835420a67b003f280945a1b376004309b3a627845100430ab396278451004035281467ab09004295831240a67b003f24098a51b376004291835240a67b003f28094a51b376004309b3a267845100430ab392678451004035281647ab090041306548b7912a003d261805b4937a0041346508b7912a003d201865b4937a003d26180b54937a003d20186b54937a003b169b3240785a0049a203796145b8004c21395a80764b004b21b5397a4086004c213958a0764b004b21b5379a4086004a469a7b302185004a469a73b0218500487296548b130a0051ab80645913720051ab8065491372004eb7509a324816005280491a23b576004f1b653027948a0053068a35b247910052a0491832b57600514b806a95137200519b80654a137200507562410a398b0052804912a3b576004f1b653207948a0053068a3b5247910052a0491382b57600514b8069a5137200519b80645a137200507562401a398b00515b8069a413720050156247a0398b004f0b653172948a00515b806a941372004ea7509b234816005015624a70398b004f0b653712948a004ea75092b34816004e27509a3b4816004d12089a534b760049a703296145b8004c25391a80764b004b23b5197a4086004c253918a0764b004b23b5179a4086004a479a6b302185004a479a63b0218500487596248b130a0051a680b45913720051a680b5491372004eb9507a324816005281490a23b576004f1365b027948a0053038a65b247910052a1490832b57600514680ba95137200519680b54a137200507462510a398b0052814902a3b576004f1365b207948a0053038a6b5247910052a1490382b57600514680b9a5137200519680b45a137200507462501a398b00515680b9a413720050146257a0398b004f0365b172948a00515680ba941372004ea9507b234816005014625a70398b004f0365b712948a004ea95072b34816004e29507a3b4816004d19082a534b76004624710a89653b004523b45897061a004620714a89653b004525b43897061a0047163ba4720598004583b45279061a004585b43279061a00446a849103b752004ca1395208764b004ab69a74032185004c8139520a764b004b71b532a94086004b91b532a74086004992037a1645b8004a369a740b21850048429657b8130a004ca5391208764b004ab79a64032185004c8539120a764b004b73b512a94086004b93b512a74086004997032a1645b8004a379a640b21850048459627b8130a004369b3a0728451004241835902a67b003eb72368541a9000418065437b912a003d5618024b937a00436ab390728451004245831902a67b003eb62378541a9000418465037b912a003d5018624b937a004225831904a67b003fa4098215b376004221835904a67b003fa8094215b37600432ab390768451004329b3a0768451004065281374ab09004045281376ab09003f5409821ab376003e4623785b1a90003c75496b301a28003f5809421ab376003e4723685b1a90003c76495b301a28003db0186245937a003db6180245937a003b269b3104785a0046247108a9653b004523b45987061a0046207148a9653b004525b43987061a0047163ba7420598004583b45729061a004585b43729061a00446a849013b752004ca1395028764b004ab69a70432185004c8139502a764b004b71b53a294086004b91b53a2740860049920371a645b8004a369a704b2185004842965b78130a004ca5391028764b004ab79a60432185004c8539102a764b004b73b51a294086004b93b51a2740860049970321a645b8004a379a604b2185004845962b78130a004369b3a7028451004241835092a67b003eb72365841a9000418065473b912a003d5618042b937a00436ab397028451004245831092a67b003eb62375841a9000418465073b912a003d5018642b937a004225831094a67b003fa4098125b376004221835094a67b003fa8094125b37600432ab397068451004329b3a7068451004065281734ab09004045281736ab09003f5409812ab376003e4623758b1a90003c754963b01a28003f5809412ab376003e4723658b1a90003c764953b01a28003db0186425937a003db6180425937a003b269b3014785a004c013958a2764b004ba1b537924086004c01395a82764b004a069a7b342185004ba1b539724086004a069a73b4218500491203796a45b80048b2965487130a004c053918a2764b004ba3b517924086004c05391a82764b004a079a6b342185004ba3b519724086004a079a63b4218500491703296a45b80048b5962487130a0047763ba124059800468471029a653b004593b45278061a00468071429a653b004595b43278061a004575b43892061a004573b45892061a00440a849631b7520047763ba214059800468471092a653b004593b45728061a00468071492a653b004595b43728061a004575b43982061a004573b45982061a00440a849361b752004379b3a260845100437ab392608451004075281643ab09004205831249a67b003f14098a52b376004379b3a6208451004201835429a67b0041706548b3912a003e57236b481a90003d461805b2937a004201835249a67b003f18094a52b37600437ab396208451004205831429a67b0041746508b3912a003e56237b481a90003d401865b2937a004075281463ab09003f140985a2b376003e572364b81a90003d46180b52937a003f180945a2b376003e562374b81a90003d40186b52937a003c3649570b1a28003c3549670b1a28003b069b3241785a00384a7b908356120037983b2465a01700366a4b1725830900384a7b98035612003236859041ba720037983b2645a01700366a4b12758309003236859401ba72003524a0b98573160031675a84b209310038497ba08356120037923b8465a0170036614ba72583090038497ba8035612003239856041ba720037923b8645a0170036614ba2758309003239856401ba72003554a0b98273160031685a74b2093100394165793ba8200036714ba65283090036514ba27683090033349a170b285600394765193ba82000367a4b1652830900365a4b127683090033319a470b2856003a6739ab5814200039916574b3a82000380a7b943856120037483b2956a0170039976514b3a8200038097ba43856120037423b8956a0170037523b8649a0170037583b2649a0170034308ba572619400394165739ba8200036714ba56283090036514ba72683090033349a107b285600394765139ba82000367a4b1562830900365a4b172683090033319a407b2856003a6739a5b81420003991657b43a82000380a7b934856120037483b2596a017003997651b43a8200038097ba34856120037423b8596a0170037523b8469a0170037583b2469a0170034308ba75261940037683b2594a0170037623b8594a0170034508ba32761940036214ba56783090033749a13b028560037683b2954a01700362a4b16578309003594a0b2587316003246859310ba720031475a862b093100362a4b156783090033719a43b028560037623b8954a0170036214ba6578309003594a0b5287316003249856310ba720031485a762b09310034508ba23761940033749a1b302856003246859130ba720031475a826b09310033719a4b302856003249856130ba720031485a726b09310031285a74b609310031275a84b60931 = true} := ⟨(), by decide +kernel⟩
private def L1_3_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 3) 0x66817605429ba30065295ba01837640066817065429ba30065295ab01837640065298ab01537640065298ba01537640064a971b6854032005bab3702694581005eb095348162a7005cba4301859672005eb093548162a7005cba4031859672005d7ab269845031005d7ab629845031005ab53762a8419000634280a79536b10060310a745b986200634250a79836b10061b3849a7621500062037b28a196450061b3649a782150006031ba74509862005fba85469320710063428a079536b100603107a45b98620063425a079836b10061b3894a76215000620372b8a196450061b3694a782150006031b7a4509862005fba8456932071005eb015348962a7005d7a42698b5031005eb013548962a7005cba5031849672005d7a46298b5031005cba5301849672005bab9702634581005ab58762a34190005894b8a0137256005894ba80137256005410267934b58a005716a0934587b20059b7139a5068240058943a801b72560055b401378562a9005716a9034587b20059b7193a50682400589438a01b72560055b403178562a900571650934a87b200560673a924581b00571659034a87b20055b453178062a90056067a3924581b0055b451378062a9005410467932b58a = true} := ⟨(), by decide +kernel⟩
private def L1_4_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 4) 0x6e0b57a9824361006db1964358a270006c71635849a20b006bba6185394072006ab09265a473810069ab6349210578006c7163584a920b006bba61853490720068b4132786a905006ab09265a743810069ab63492015780068b413278a6905006771b62548039a = true} := ⟨(), by decide +kernel⟩
private def L1_5_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 5) 0x72b97a150864320071b3a210459768007089a1b5230764006fa0215463897b006f215a0463897b = true} := ⟨(), by decide +kernel⟩
private def L1_6_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 6) 0x7c734612b5a0980081ba96483271050084065b1827a9430075b7a846395102007e95a27068b31400850b94285a6371007bb9561208374a0082b53849602a170080289173540ba6007fba5908761243008465031827a94b0083b91a7085623400743b05a82946710082b35749602a180079390ba57481620078ba26803415790081ba95483271060080289673540ba1007fba5308761249007706271a893b450076b89327a65410007ea9547068b312007db539814a7620007c347812b5a096007bb59a12083746007a83b720a5694100793902a574816b0078ba2980341576007706251a893b470076b89027a654130075b7a24639510800743b01a829467500738a54091236b7 = true} := ⟨(), by decide +kernel⟩
private def L1_7_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 7) 0x93307a846915b200898306a275b49100903a015487296b0093367a840915b2008d14680237a59b008d13680247a59b0090380154a7296b0092b4a60758923100898706a235b4910074536a20b748190091362a9578b4010097b4386a1702950091302a9758b461008c3a179b2540680093347a86b91502008d12680497a53b008fa517b02469830093307a8b691542008eb51093467a820097ba38649702150094b34951a706820096608194b2735a0095b046a1239587008d13680947a52b008fa817b2046953008eb81094367a52008b7492a6b853010083ba2781936045008fa017b5846923008fa817b50469230087601b3749a825009034015a67298b0094b149538706a20090380156a7294b008ab047a13596280093347a80b9156200898206a395b4710091352a9608b47100933b7a80491562008eb31095867a420092b4a6035892710091302a9658b471008eb81095367a4200898906a325b4710086b03468a529170097b1386a4702950091352a9708b4610091372a9568b401008c3b17926540a800903a015687294b0094b849531706a2009036015a47298b008ab147a32596080093367a8b091542008d14680937a52b0097b438691702a500966b819402735a0095b246a1039587008fa017b28469530094b1495a87063200933b7a86491502008eb31094867a52008b7b92a6485301008fa217b0546983008eb41093567a82008d19680427a53b0083b92781a36045008d12680397a54b00903401586729ab00898206a795b4310092b7a6043892510074506a231748b9008fa517b82469030087671b3029a84500898306a975b4210091362a9078b451008eb51098467a320092b3a6047892510086b834601529a70091372a9068b451008c3b179a65402800903601584729ab008ab147a0259638008b7692a40853b1008fa217b8546903008eb41098567a32008d19680327a54b0083b1278a43609500898706a935b4210074536a21b74809008c36179ab54028008b7492a0b853610083ba27849360150087601b3249a875008ab247a015963800898906a725b4310086b03461a529870088a237890b14560087621b3079a8450086b134608529a70074516a230748b9 = true} := ⟨(), by decide +kernel⟩
private def L1_8_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 8) 0xb2a180275b394600b179506a38b41200b3268a3019457b00b2a187205b394600b1795a6038b41200b0984a67b1352000b098476ab1352000af2743508ab96100aea3451b02869700ad94802b7153a600ab498a6052b17300aab718502396a400ac093718b4a56200a89a58b237641000a93749825b160a00a7394625ab071800aea34b1502869700ad948b207153a600ac093817b4a56200ab49806a52b17300aab710582396a400a93742895b160a00a89a52b837641000a7394526ab071800a665721043b9a800a4124b50396a8700a665701243b9a800a52143b85709a600a52148b35709a600a412405b396a8700a30b78329641a500a2927a835b410600a292738a5b410600a13b465781902a009d2917b846530a009e89602b347a15009c908a416725b300a00ba62819457300a00ba826194573009fa7b591603842009e896b20347a15009d2918b746530a009c90814a6725b3009b9130b45a27860099a21460397b58009b9134b05a2786009a1354b28a7690009a1352b48a76900099a21064397b58009805867132b4a9 = true} := ⟨(), by decide +kernel⟩
private def L1_9_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 9) 0xd4509478612a3b00d37013b48a652900d2b97346851a0200d141b709a2365800d0b3827159064a00cf29b54176a08300ce2b39067a418500cdb35914a6208700cc923605147a8b00cbb95162478a0300ca6a7342018b9500c9ba325970418600c8b1764825a90300c77a40213598b600c6ba246975031800c57681a34205b900c4b8639a57014200c3b9725381a04600c21a704385629b00c1ba062913587400c0b38a6754102900bf7258a943061b00beb0a19658324700bdb9486215307a00bc1952860ab74300bbba549107632800bab018725934a600b9530471b68a9200b8ba124638507900b743b2756a190800b6b69025a4173800b5b76504392a1800b4728094b1536a = true} := ⟨(), by decide +kernel⟩
private def L1_10_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 10) 0xd6b72a3695014800d541529073ba68 = true} := ⟨(), by decide +kernel⟩
private def L1_11_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 11) 0xde140367892b5a00ddb0453a28976100dc04561b3892a700dbb8172690a43500ddb045a328976100da79832b65a04100d9ba628915743000dc0456b13892a700dbb8176290a43500da7983b265a04100d9ba629815743000d8b3158492607a00d784b1937605a2 = true} := ⟨(), by decide +kernel⟩
private def L1_12_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 12) 0xe02940ab57683100e02049ab57683100dfa53076b4298100e02497ab50683100e1089327456ab100e02079ab54683100deb64195273a8000e02970ab54683100e1039827456ab100e02794ab50683100deb14695273a8000e02407ab59683100dfa35476b0298100e02704ab59683100deb46795213a8000dfa54076b3298100deb67195243a8000dfa45376b0298100d5345169a2870b = true} := ⟨(), by decide +kernel⟩
private def L1_13_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 13) 0xf2b7a54016283900f1639a7815240b00f0ba265309817400efb798514036a200ee3809ab17245600edba395216704800ec4152690b8a7300ebb9653712048a00eab296a485031700e9ba951603824700e8ba842056793100e742658ab1307900e6ba534610728900e5a725b943806100e4ba438501926700e397428a5b36010086b0a84719265300e2b9a4580623170088209576a418b3 = true} := ⟨(), by decide +kernel⟩
private def L1_14_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 14) 0x1101785609243ba010b60195b23a84701069061543ab8720105576b38a1409201121539408a2b67008bb69273a458010111362405a8197b010f3540a619b287008eb3104a957682010eba5138602974010cb56329a08741010a48065ba2371900feb9681345a027010415a832049b6701031584b7a629030102b613497a05820089320674a8b591007bb642918537a00111632405a7198b0109b462903157a80101a4325108b9670100ba590436721801101785609b432a010f3540a618b297008eb3104a987652010db518927064a30108a2456317980b0107ba347580129600ffb4738906a21500feb1035879a624009245a6720b9831007fba4890651237010eab5138672904010db518927a640300fd978b2531046a00fcb2710348695a010cb56329a4870100fb4510238769ab00faba1250378649010b60195b24a837010a48065ba1372900feb9681342a0570109b462903a57180108a2456310987b0107ba347589120600f9593827ab406100f8b9824653a01700f63584a92761b000edba4695237810010690615437b8a20105576b38a94012010415a832069b4701031584b7a029630102b613497805a20089320674a9b581007bb642918a37500101a4325106b9870100ba590431726800ffb4738901a26500feb1035872a694009245a6720398b1007fba489063125700fd978b2536041a00fcb2710345698a00fb4510238a697b00faba125034867900f9593827a640b100f8b9824651a03700f63584a92b617000edba469521783000f797b0281435a600f67a19b403685200ebb18253790a6400f5b89a3216547000f41409352678ab00e6ba801465793200f3568a910b37420076b3170268549a007a7140b258693a = true} := ⟨(), by decide +kernel⟩
private def L1_15_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 15) 0x119b043768259a1010fa86315720b9401166b8125a47039011c81029475a36b01121604857b92a3011a9ab4803517260116538126a470b901196a437b825901010f59631a720b8400960416ab983752011b4750b836a291009334a6208751b900930ba6238751490085948b50a72613011478a6543b2091011449a6573b2081011b7450b936a28101132318b69547a001086a3712b859040118362571a4b89001190b437a825961010a85b2a49763100118312576a4b89001190a437b825961010a84b2a5976310009343a62b87510900934ba62387510900809231584a706b011474a6583b2091011447a6593b2081011b7950b436a28101132618b39547a00119b643708259a1010fa56318720b94011a90b48a35172601196b437a825901010f5a6319720b84011665812ba470390116568123a470b9011c84029175a36b01121504867b92a3009303a62b875149011b4850b736a291009330a6248751b900960b16a49837520085908b54a72613011aa9b4823517060118132579a4b8600118962571a4b8300117135a80692b74011635812ba4706901163b8125a4706901158a271536049b0118912576a4b8300118192573a4b860011aa2b4893517060117105a83692b740119a643708259b1010f956318720ba4011494a6583b20710119a043768259b1010a48b2a197635001080a3712b85964011498a6543b2071010a41b2a8976350010f986315720ba400ee037948b5a216010a58b2a1976340010a51b2a897634000ee137948b5a2060118632579a4b8100117375a81692b04010f8a6319720b54011487a6593b20410108a63710b85924010a15b2a497638000ee317940b5a28601159a271536048b0116b68123a470590115a9271836045b011261048a7b925301126a04817b925300e7641b02a783590118692573a4b8100117315a87692b040116b38126a470590115a8271936045b010a14b2a5976380011489a6573b20410108a03716b85924010f89631a720b5400ee307941b5a2860093b0a6248751390085498b51a7260301133218ba9547600093b4a62087513900802931564a708b00806231584a709b01133a18b295476000802631594a708b0085418b59a726030070a86b39742510 = true} := ⟨(), by decide +kernel⟩
private def L1_16_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 16) 0xf9b5892630417a00f9b5829630417a00f9b2859630417a0077701625b439a8011449a687b10523009156430782b9a1011449a867b105230109ba2491675803009156403782b9a10109ba2941675803010b54960318a7b20081b54a961072830106a9107568b2430106a9170568b2430106a7190568b24300e8ba2845137069011446a987b10523009153460782b9a1011448a967b105230109b42a91675803010b56940318a7b20109b92a41675803009150463782b9a10081ba4596107283011446a897b10523009153406782b9a1011448a697b105230109b429a1675803010b56904318a7b20109b924a1675803009150436782b9a10081ba4956107283010184256a39b710010185246a39b710007c63148709a52b010184265a39b710010186245a39b71000efb759482a3106010185264a39b710007c63184709a52b010186254a39b71000efb754982a310600ec0461523789ba00efb457982a3106007c68134709a52b0071b34a21980765 = true} := ⟨(), by decide +kernel⟩
private def L1_17_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 17) 0x121b21a0964583700df503682417a9b00d9ba83649172050120b863495071a2011fba9713426805011e71a8b9260345011dba386520749100d8b847103965a2 = true} := ⟨(), by decide +kernel⟩
private def L1_18_g1b : {_u : Unit // level T2_g1b 140 294 (item T1_g1b 104 18) 0x122180a6b9742350122170a6b984235011e278a09b1463501228a01532749b60123b9a5614870320124031b952a78460121b6a259013487012507492a5368b1012503492a5768b10120b8357946a01201240a1b952378460123b8a56149703201228701532a49b60121b1a25906348700e094b75210836a00dc14a0863b752900e090b75214836a00ddb063852a147900da274b5369180a00ddba638520147900dc1ba08634752900d6b73a48629051 = true} := ⟨(), by decide +kernel⟩
theorem dead1_g1b : ∀ i < 19, Dead (item T1_g1b 104 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_g1b L1_0_g1b.2
  · exact level_ok dead2_g1b L1_1_g1b.2
  · exact level_ok dead2_g1b L1_2_g1b.2
  · exact level_ok dead2_g1b L1_3_g1b.2
  · exact level_ok dead2_g1b L1_4_g1b.2
  · exact level_ok dead2_g1b L1_5_g1b.2
  · exact level_ok dead2_g1b L1_6_g1b.2
  · exact level_ok dead2_g1b L1_7_g1b.2
  · exact level_ok dead2_g1b L1_8_g1b.2
  · exact level_ok dead2_g1b L1_9_g1b.2
  · exact level_ok dead2_g1b L1_10_g1b.2
  · exact level_ok dead2_g1b L1_11_g1b.2
  · exact level_ok dead2_g1b L1_12_g1b.2
  · exact level_ok dead2_g1b L1_13_g1b.2
  · exact level_ok dead2_g1b L1_14_g1b.2
  · exact level_ok dead2_g1b L1_15_g1b.2
  · exact level_ok dead2_g1b L1_16_g1b.2
  · exact level_ok dead2_g1b L1_17_g1b.2
  · exact level_ok dead2_g1b L1_18_g1b.2
private def L0_0_g1b : {_u : Unit // level T1_g1b 104 19 G1b 0x12ba48396512070011ba9518246730000ca8496231b057000bba7610298543000aba98574306120012ba43985612070011ba91854267300010b87a36019245000fa6b128793540000eba1437086592000dba983567420100088620a1b739450009ba9741362058000820a861b739450007b16a532780490006ba90837465210005ba9876521430000ca8496213b057000bba7610928543000aba985734061200088620a17b39450009ba9741632058000820a8617b39450007b16a537280490006ba90834765210005ba98762514300003b78a254936010004ba97083456120003ba2578493601000256094b7a28310001ba82610734950000ba9875203461 = true} := ⟨(), by decide +kernel⟩
theorem dead_g1b : Dead G1b := level_ok dead1_g1b L0_0_g1b.2
def T1_g3a : ℕ := 0x9406400c60700490628080c0002c014c0700432449060a0000000d80620450c4a040800000000003a015034b0206
def T2_g3a : ℕ := 0xa028144c215010309102601a6125070c8196084c042141410c08a068c0a5070c000a098904814181480a800e28a6050ca0150840519108a04902c0232195070c000c403401240c807204500e8546050ca088506103042822611110942385070c000a808224821b01030c108c2926050c00090482850a3011901600a45306050c84881248242920a11808c04610b5070c000c18a809028608050d00868896050c0008308094814282431110251236050c000000c14a089028c08211418467030cc408a06804214121940c108a48c5070c000851601580418230112094c306050c000000d10a2088184280c4068547030c0009808124032061421140aa5226050c0000008c080a48924811802c0697030c0008284604033240a20520319226050c000000a408304c41600520490e17030c00000000082841820c10a0c91588010c000a409215401821180d00451626050c0000009488034442c011106104d7030c0009028245804283402b01211386050c0000004052161840a209104c6847030b00042330122809108a04901c5096050b000a0162040325020a1050c93816050c0006205084c041324415004a4616050b0009404a04512812600c208c1d06050c00000030218915012402300e1927030a00058045042140c3200a403a6226050b000c209048918424c02411488546050c00090853048838014201a00d1686050c0000002481441090d108a06205c7030a00000060130424223810a0a22137030b000c2070049444222406102a5306050c00000090662050145018816050c7030c000c04a4090989020c0a40468156050c0000004812a41110d008a0452837030b0009124282212061a006200b8266050c0000006284824444111420c14707030b000a4081242230229420904328a6050c00000029214111410a0700193307030a0000008314824182901c01140b87030c00000044240922318209800e24a7030b000000a10940809602288264a227030c0000000007004281180c900e18a8010b0000005803022841090d20a11e07030b0000008096102422211410872897030c0000000003042a012a0610342628010a00000048420612208a06501c4077030b000000c08a028214601a40388647030c0000000002521a01140910380d48010a00000080c5104414242940074867030c00000000060418410a0460350968010b0000008184122031860620541327030c00000000029020c1850e008a0998010a0000000006c04211420640581e08010b0000000009206102240a206922a8010c0000005204884414143181037027030b0000008507401110b004a01c4527030c0000000002a21280c109800d0ca8010a00000000042125218111801501b8010b00000050423415012110a0c43847030b00000000010908504e0340130658010900000094088a5082481211143887030c00000000028820310505a0290998010a000000c04a208c080a501452d107030c00000000028214a12405400708e8010a0000000004e02482242121217208010b000000000c202141a104c0265248010c0000000004812e019008a0342a48010b00000000094045420508602c5448010c
private def R0_g3a : {_u : Unit // run T2_g3a 128 0 8 = true} := ⟨(), by decide +kernel⟩
private def R1_g3a : {_u : Unit // run T2_g3a 128 8 5 = true} := ⟨(), by decide +kernel⟩
private def R2_g3a : {_u : Unit // run T2_g3a 128 13 5 = true} := ⟨(), by decide +kernel⟩
private def R3_g3a : {_u : Unit // run T2_g3a 128 18 5 = true} := ⟨(), by decide +kernel⟩
private def R4_g3a : {_u : Unit // run T2_g3a 128 23 5 = true} := ⟨(), by decide +kernel⟩
private def R5_g3a : {_u : Unit // run T2_g3a 128 28 4 = true} := ⟨(), by decide +kernel⟩
private def R6_g3a : {_u : Unit // run T2_g3a 128 32 2 = true} := ⟨(), by decide +kernel⟩
private def R7_g3a : {_u : Unit // run T2_g3a 128 34 2 = true} := ⟨(), by decide +kernel⟩
private def R8_g3a : {_u : Unit // run T2_g3a 128 36 2 = true} := ⟨(), by decide +kernel⟩
private def R9_g3a : {_u : Unit // run T2_g3a 128 38 3 = true} := ⟨(), by decide +kernel⟩
private def R10_g3a : {_u : Unit // run T2_g3a 128 41 2 = true} := ⟨(), by decide +kernel⟩
private def R11_g3a : {_u : Unit // run T2_g3a 128 43 2 = true} := ⟨(), by decide +kernel⟩
private def R12_g3a : {_u : Unit // run T2_g3a 128 45 2 = true} := ⟨(), by decide +kernel⟩
private def R13_g3a : {_u : Unit // run T2_g3a 128 47 2 = true} := ⟨(), by decide +kernel⟩
private def R14_g3a : {_u : Unit // run T2_g3a 128 49 2 = true} := ⟨(), by decide +kernel⟩
private def R15_g3a : {_u : Unit // run T2_g3a 128 51 3 = true} := ⟨(), by decide +kernel⟩
private def R16_g3a : {_u : Unit // run T2_g3a 128 54 1 = true} := ⟨(), by decide +kernel⟩
private def R17_g3a : {_u : Unit // run T2_g3a 128 55 2 = true} := ⟨(), by decide +kernel⟩
private def R18_g3a : {_u : Unit // run T2_g3a 128 57 2 = true} := ⟨(), by decide +kernel⟩
private def R19_g3a : {_u : Unit // run T2_g3a 128 59 1 = true} := ⟨(), by decide +kernel⟩
private def R20_g3a : {_u : Unit // run T2_g3a 128 60 2 = true} := ⟨(), by decide +kernel⟩
private def R21_g3a : {_u : Unit // run T2_g3a 128 62 2 = true} := ⟨(), by decide +kernel⟩
private def R22_g3a : {_u : Unit // run T2_g3a 128 64 1 = true} := ⟨(), by decide +kernel⟩
private def R23_g3a : {_u : Unit // run T2_g3a 128 65 2 = true} := ⟨(), by decide +kernel⟩
private def R24_g3a : {_u : Unit // run T2_g3a 128 67 2 = true} := ⟨(), by decide +kernel⟩
private def R25_g3a : {_u : Unit // run T2_g3a 128 69 1 = true} := ⟨(), by decide +kernel⟩
private def R26_g3a : {_u : Unit // run T2_g3a 128 70 1 = true} := ⟨(), by decide +kernel⟩
private def R27_g3a : {_u : Unit // run T2_g3a 128 71 1 = true} := ⟨(), by decide +kernel⟩
theorem dead2_g3a : ∀ i < 72, Dead (item T2_g3a 128 i) := by
  intro i hi
  by_cases h0 : i < 8
  · exact run_ok R0_g3a.2 i (by omega) (by omega)
  by_cases h1 : i < 13
  · exact run_ok R1_g3a.2 i (by omega) (by omega)
  by_cases h2 : i < 18
  · exact run_ok R2_g3a.2 i (by omega) (by omega)
  by_cases h3 : i < 23
  · exact run_ok R3_g3a.2 i (by omega) (by omega)
  by_cases h4 : i < 28
  · exact run_ok R4_g3a.2 i (by omega) (by omega)
  by_cases h5 : i < 32
  · exact run_ok R5_g3a.2 i (by omega) (by omega)
  by_cases h6 : i < 34
  · exact run_ok R6_g3a.2 i (by omega) (by omega)
  by_cases h7 : i < 36
  · exact run_ok R7_g3a.2 i (by omega) (by omega)
  by_cases h8 : i < 38
  · exact run_ok R8_g3a.2 i (by omega) (by omega)
  by_cases h9 : i < 41
  · exact run_ok R9_g3a.2 i (by omega) (by omega)
  by_cases h10 : i < 43
  · exact run_ok R10_g3a.2 i (by omega) (by omega)
  by_cases h11 : i < 45
  · exact run_ok R11_g3a.2 i (by omega) (by omega)
  by_cases h12 : i < 47
  · exact run_ok R12_g3a.2 i (by omega) (by omega)
  by_cases h13 : i < 49
  · exact run_ok R13_g3a.2 i (by omega) (by omega)
  by_cases h14 : i < 51
  · exact run_ok R14_g3a.2 i (by omega) (by omega)
  by_cases h15 : i < 54
  · exact run_ok R15_g3a.2 i (by omega) (by omega)
  by_cases h16 : i < 55
  · exact run_ok R16_g3a.2 i (by omega) (by omega)
  by_cases h17 : i < 57
  · exact run_ok R17_g3a.2 i (by omega) (by omega)
  by_cases h18 : i < 59
  · exact run_ok R18_g3a.2 i (by omega) (by omega)
  by_cases h19 : i < 60
  · exact run_ok R19_g3a.2 i (by omega) (by omega)
  by_cases h20 : i < 62
  · exact run_ok R20_g3a.2 i (by omega) (by omega)
  by_cases h21 : i < 64
  · exact run_ok R21_g3a.2 i (by omega) (by omega)
  by_cases h22 : i < 65
  · exact run_ok R22_g3a.2 i (by omega) (by omega)
  by_cases h23 : i < 67
  · exact run_ok R23_g3a.2 i (by omega) (by omega)
  by_cases h24 : i < 69
  · exact run_ok R24_g3a.2 i (by omega) (by omega)
  by_cases h25 : i < 70
  · exact run_ok R25_g3a.2 i (by omega) (by omega)
  by_cases h26 : i < 71
  · exact run_ok R26_g3a.2 i (by omega) (by omega)
  exact run_ok R27_g3a.2 i (by omega) (by omega)
private def L1_0_g3a : {_u : Unit // level T2_g3a 128 72 (item T1_g3a 92 0) 0x1b0a1389562740000901753a6482b = true} := ⟨(), by decide +kernel⟩
private def L1_1_g3a : {_u : Unit // level T2_g3a 128 72 (item T1_g3a 92 1) 0xdb276985431a0000c5702a6b98143000bba8217495630000c5702a6b89143000bba8217459630000aba57142963080009b13092a457860008ba98627135040007052473ab19860006ba28435167090009b13092a547860008ba98627315040007052473a1b9860006ba2843561709000595734a2618b00004ba45310687290003b413a52768900003b413a52678900002946385170a2b = true} := ⟨(), by decide +kernel⟩
private def L1_2_g3a : {_u : Unit // level T2_g3a 128 72 (item T1_g3a 92 2) 0x2e5483201a67b90021a72491038b6500311637a52b9408001b0812a973654b002e548320a167b9002ab6938572410a002939278b5a04160026b703a92854610021a72491308b65002ab6938527410a003329107834b5a60016b8a67243509100311637a5b29408001b0812a937654b002939278ba504160026b703a9825461003329107843b5a60016b8a67234509100136819023b475a0030b5a40236198700324128a697b350000fb0891634a725002530879a1624b5002fb28190745a6300316139a52b7408001cb465a1870923002fb28190475a630028026a189745b30027ba278651049300316139a5b27408001cb465a17809230028026a187945b30027ba27861504930030b5a10236498700113b57610928a40010ba4897652013002351487b9630a2002fb28590741a63002e4586201a37b90022b815376429a0002db2549a381076002c238ab6950417002bba4068253791002ab6948527310a001fa53209b64781001eba5764301928002993208ba574160019b354079216a8002802641879a5b30027ba20861574930026b705a982346100184a32b06817590017ba6305248179002351487b6930a2002fb28590471a63002e458620a137b90022b815374629a0002db2549a831076002c2380b695a417002bba4368250791002ab6948572310a001fa532096b4781001eba5764031928002993208b5a74160019b354072916a8002802641897a5b30027ba20865174930026b705a928346100184a32b08617590017ba6305428179002530829a1674b5002494317856b20a002351437b9680a20022b812376459a000217a2891034b650020b8430a719526001d163ba4280597001cb460a1875923001b8016a973254b001ab916235a0748002351437b6980a20022b812374659a0001fa534096b2781001eba51640379280019b351072946a800184a31b08627590017ba680542317900217a2891304b650020b8430a179526001fa53409b62781001eba51643079280016b8a57243609100159167a543820b0014ba2984351607001d163ba4820597001cb460a1785923001b8016a937254b001ab91623a507480019b351079246a800184a31b06827590017ba68052431790016b8a57234609100159167a534820b0014ba298453160700138614023b975a0012b370829a546100113b52610978a40010ba4297658013000fb08a16349725000ea41075b86329 = true} := ⟨(), by decide +kernel⟩
private def L1_3_g3a : {_u : Unit // level T2_g3a 128 72 (item T1_g3a 92 3) 0x462658031794ba00470258619b37a4003f7b6253849a01003e6185ab02943700462568031794ba00470528619b37a4003f76b253849a01003e6815ab02943700465286431790ba00465826431790ba0040b902184763a500428712693ba05400428172693ba05400410236579ba8410044a152709b68430043837916ba05420044a512709b68430043873916ba05420045a864b31250970038b29431a067580038b92431a067580037b841a352970600472085619b37a400466285031794ba003fb72653849a01003e1658ab02943700462568431790ba00468562431790ba00409b20184763a500465286031794ba00475082619b37a4003f672b53849a01003e8651ab02943700421827693ba05400427821693ba05400412063579ba8410044a152809b67430043837956ba014200458a46b312509700445a21709b68430043789316ba054200389b4231a0675800382b4931a0675800378b14a352970600472805619b37a400466825031794ba003fb27653849a01003e1568ab02943700462658431790ba00468652431790ba004092b0184763a500465826031794ba00475802619b37a4003f627b53849a01003e8561ab02943700421287693ba05400427281693ba05400412603579ba8410044a512809b67430043873956ba014200458a4603125b97004452a1709b68430043798316ba0542003894b231a06758003824b931a06758003781b4a352970600466285431790ba00466825431790ba0040290b184763a500478250619b37a400468652031794ba003f2b6753849a01003e5186ab02943700478520619b37a400468562031794ba003f26b753849a01003e5816ab02943700422178693ba05400422718693ba05400416230579ba8410045a86403125b9700445a21809b67430043789356ba0142004452a1809b67430043798356ba01420038492b31a067580038429b31a067580037184ba352970600428712093ba65400428172093ba65400410236879ba54100421827093ba65400427821093ba65400412063879ba54100421287093ba65400427281093ba65400412603879ba54100422178093ba65400422718093ba65400416230879ba541003b65b08731942a003a2817645930ba003b6b508731942a003a2187645930ba003a8271645930ba003a8721645930ba003905978b613a42003fb726a3849501003e16584b029a37003fb276a3849501003e15684b029a370040290b384761a5003dba7390842615003db7a390842615003c0935ab187426003f7b62a3849501003e61854b029a37004092b0384761a5003f2b67a3849501003e51864b029a37003d7b3a90842615003dab3790842615003c9053ab187426003f76b2a3849501003e68154b029a3700409b20384761a5003f26b7a3849501003e58164b029a37003d73ba90842615003da3b790842615003c9503ab1874260040b902384761a5003f672ba3849501003e86514b029a37003f627ba3849501003e85614b029a37003d37ab90842615003d3a7b90842615003c5930ab187426003b65b04731982a003a2817045936ba003b6b504731982a003a2187045936ba003a8271045936ba003a8721045936ba00390597ab6138420038b29471a063580038b92471a063580037b84173529a0600389b4271a0635800382b4971a0635800378b1473529a06003894b271a06358003824b971a06358003781b473529a060038492b71a063580038429b71a063580037184b73529a060036604a25b3798100351b94a60382750036640a25b37981003519b4a60382750035b149a60382750035b419a60382750034529b0381a764 = true} := ⟨(), by decide +kernel⟩
theorem dead1_g3a : ∀ i < 4, Dead (item T1_g3a 92 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_g3a L1_0_g3a.2
  · exact level_ok dead2_g3a L1_1_g3a.2
  · exact level_ok dead2_g3a L1_2_g3a.2
  · exact level_ok dead2_g3a L1_3_g3a.2
private def L0_0_g3a : {_u : Unit // level T1_g3a 92 4 G3a 0x3b89a032746150002ba54103876290001ba98154306720000ba9876130452 = true} := ⟨(), by decide +kernel⟩
theorem dead_g3a : Dead G3a := level_ok dead1_g3a L0_0_g3a.2
def T1_g3b : ℕ := 0x4112211281030c500d8070b0001821090710070a190509c015404884262506048070c00038010607400d0949050a00000009806601304aa03080006101030980741149050b0000001b004302c0e0a030900000000004303c029b0107
def T2_g3b : ℕ := 0x90181254040a3082621901061a25070c000e404051410c20a104c0138516050c000000c0248842120615202a5037030c80c48840632420910a0580450ac5070c000a019205144811481030253116050c0005a040c3041421090640151946050b000a809107402212140980326186050c0000004902861300c10a801a1947030b93050848222214210501600b9825070c0009205012901881140720195506050c0004c13022841a009206200e08b6050b0008428306281220830250162a26050c0000004c041422510c0580460c57030b00051030829018414103c0131706050b000d014842c02030b00890251c16050c000d40a808148094900700139126050c0000008506105204481460c16447030c0000004822291030c10320156037030b000000a8090884148802901ea187030c0000000004884602851c00924a18010b0008245414282211301060a29606050c0000005104a84062140d00136187030b0000009088a04623801301053227030c00000000022214c08a03801320e8010a000a108425441120d00380156506050c00000030228426021112405c20e7030a0000007004302a421115001a2d07030b0000000001451120d004a038071801090000004214182281480e400e0b87030b0000008a851030226012110c9227030c00000000023011c0850610261648010a00000000040d2111811120704138010b00084a6204503042902410e0a446050cc306402241c006205104c0298e05070c000c108a184880630408c0349056050c000b0084281180c4842141258646050c00088181268210306205100d4076050c0000008325402061a010a0831527030c000000c109248888416024c0e047030c0000000009024502c11440689c08010c000000c285014443040850164347030c00090470040c1411281120a61856050c0000004383102241c01221051a87030b000d0081249038211107001c3306050c00000038020a1130c40a20890d27030a000000c814282211600260138617030c0000000005812882220b00644a48010b0000005033802422212181247087030b0000009028608188054482a8a097030c0000000002b01880c10190070a38010a000000c14680460142058045c427030c0000000004c420a18806805124c8010b000000000c0322416009202a0638010c0000008064243040f004c0158a47030c00000000020a1d012808904c05a8010a0000000004842a01880c20714b08010b000000000e003022a0209154b408010c0009146404824284053201485906040c0000006841500a80830620493c07020b00060140632028424808a0533126040b000a80601460320218056049a426040c00080645040c3042481430a40c56040c000a408117004182850d00322346040c00000068018111608c0700192927020b0000008845884142821110700b87020c00084281464023019006501a1516040c00000048629024411803202541c7020b000000c06a809202600580458527020c000000000d0030808304e0325068000c0000006045882a009204503408d7020b00000090141c308212182070d107020c0000008385022211901410a4d207020c00000000060419010c0830740a58000b000000a145203402090a20612b07020c00000000060829026110608a2468000b00000000084244934009203405c8000c00000091070014412808b0153037020c00000000058042429210c0452858000b0000004824112221a104a0161437020b000000b024c024110506805414a7020c0000000002701c010c1030981318000a0000005103802491601060a11197020b00000000011310c08a0850640368000900000084140a3122c01440680537020c00000000044128615010c0e06448000b00000000081150420318106c20d8000c0000008c4490308260214203a887020c0000000002111811280ca04520b8000a00000000042a2882502051826038000b00000000054027020a0830260d28000b00000000080561848413004601e8000c00000000040c21814808a0714298000b00000000090289170016010c1198000c
private def R0_g3b : {_u : Unit // run T2_g3b 128 0 17 = true} := ⟨(), by decide +kernel⟩
private def R1_g3b : {_u : Unit // run T2_g3b 128 17 11 = true} := ⟨(), by decide +kernel⟩
private def R2_g3b : {_u : Unit // run T2_g3b 128 28 5 = true} := ⟨(), by decide +kernel⟩
private def R3_g3b : {_u : Unit // run T2_g3b 128 33 7 = true} := ⟨(), by decide +kernel⟩
private def R4_g3b : {_u : Unit // run T2_g3b 128 40 5 = true} := ⟨(), by decide +kernel⟩
private def R5_g3b : {_u : Unit // run T2_g3b 128 45 4 = true} := ⟨(), by decide +kernel⟩
private def R6_g3b : {_u : Unit // run T2_g3b 128 49 1 = true} := ⟨(), by decide +kernel⟩
private def R7_g3b : {_u : Unit // run T2_g3b 128 50 2 = true} := ⟨(), by decide +kernel⟩
private def R8_g3b : {_u : Unit // run T2_g3b 128 52 4 = true} := ⟨(), by decide +kernel⟩
private def R9_g3b : {_u : Unit // run T2_g3b 128 56 2 = true} := ⟨(), by decide +kernel⟩
private def R10_g3b : {_u : Unit // run T2_g3b 128 58 2 = true} := ⟨(), by decide +kernel⟩
private def R11_g3b : {_u : Unit // run T2_g3b 128 60 1 = true} := ⟨(), by decide +kernel⟩
private def R12_g3b : {_u : Unit // run T2_g3b 128 61 4 = true} := ⟨(), by decide +kernel⟩
private def R13_g3b : {_u : Unit // run T2_g3b 128 65 4 = true} := ⟨(), by decide +kernel⟩
private def R14_g3b : {_u : Unit // run T2_g3b 128 69 4 = true} := ⟨(), by decide +kernel⟩
private def R15_g3b : {_u : Unit // run T2_g3b 128 73 4 = true} := ⟨(), by decide +kernel⟩
private def R16_g3b : {_u : Unit // run T2_g3b 128 77 2 = true} := ⟨(), by decide +kernel⟩
private def R17_g3b : {_u : Unit // run T2_g3b 128 79 1 = true} := ⟨(), by decide +kernel⟩
private def R18_g3b : {_u : Unit // run T2_g3b 128 80 2 = true} := ⟨(), by decide +kernel⟩
private def R19_g3b : {_u : Unit // run T2_g3b 128 82 2 = true} := ⟨(), by decide +kernel⟩
private def R20_g3b : {_u : Unit // run T2_g3b 128 84 1 = true} := ⟨(), by decide +kernel⟩
private def R21_g3b : {_u : Unit // run T2_g3b 128 85 2 = true} := ⟨(), by decide +kernel⟩
private def R22_g3b : {_u : Unit // run T2_g3b 128 87 2 = true} := ⟨(), by decide +kernel⟩
private def R23_g3b : {_u : Unit // run T2_g3b 128 89 1 = true} := ⟨(), by decide +kernel⟩
private def R24_g3b : {_u : Unit // run T2_g3b 128 90 2 = true} := ⟨(), by decide +kernel⟩
private def R25_g3b : {_u : Unit // run T2_g3b 128 92 1 = true} := ⟨(), by decide +kernel⟩
theorem dead2_g3b : ∀ i < 93, Dead (item T2_g3b 128 i) := by
  intro i hi
  by_cases h0 : i < 17
  · exact run_ok R0_g3b.2 i (by omega) (by omega)
  by_cases h1 : i < 28
  · exact run_ok R1_g3b.2 i (by omega) (by omega)
  by_cases h2 : i < 33
  · exact run_ok R2_g3b.2 i (by omega) (by omega)
  by_cases h3 : i < 40
  · exact run_ok R3_g3b.2 i (by omega) (by omega)
  by_cases h4 : i < 45
  · exact run_ok R4_g3b.2 i (by omega) (by omega)
  by_cases h5 : i < 49
  · exact run_ok R5_g3b.2 i (by omega) (by omega)
  by_cases h6 : i < 50
  · exact run_ok R6_g3b.2 i (by omega) (by omega)
  by_cases h7 : i < 52
  · exact run_ok R7_g3b.2 i (by omega) (by omega)
  by_cases h8 : i < 56
  · exact run_ok R8_g3b.2 i (by omega) (by omega)
  by_cases h9 : i < 58
  · exact run_ok R9_g3b.2 i (by omega) (by omega)
  by_cases h10 : i < 60
  · exact run_ok R10_g3b.2 i (by omega) (by omega)
  by_cases h11 : i < 61
  · exact run_ok R11_g3b.2 i (by omega) (by omega)
  by_cases h12 : i < 65
  · exact run_ok R12_g3b.2 i (by omega) (by omega)
  by_cases h13 : i < 69
  · exact run_ok R13_g3b.2 i (by omega) (by omega)
  by_cases h14 : i < 73
  · exact run_ok R14_g3b.2 i (by omega) (by omega)
  by_cases h15 : i < 77
  · exact run_ok R15_g3b.2 i (by omega) (by omega)
  by_cases h16 : i < 79
  · exact run_ok R16_g3b.2 i (by omega) (by omega)
  by_cases h17 : i < 80
  · exact run_ok R17_g3b.2 i (by omega) (by omega)
  by_cases h18 : i < 82
  · exact run_ok R18_g3b.2 i (by omega) (by omega)
  by_cases h19 : i < 84
  · exact run_ok R19_g3b.2 i (by omega) (by omega)
  by_cases h20 : i < 85
  · exact run_ok R20_g3b.2 i (by omega) (by omega)
  by_cases h21 : i < 87
  · exact run_ok R21_g3b.2 i (by omega) (by omega)
  by_cases h22 : i < 89
  · exact run_ok R22_g3b.2 i (by omega) (by omega)
  by_cases h23 : i < 90
  · exact run_ok R23_g3b.2 i (by omega) (by omega)
  by_cases h24 : i < 92
  · exact run_ok R24_g3b.2 i (by omega) (by omega)
  exact run_ok R25_g3b.2 i (by omega) (by omega)
private def L1_0_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 0) 0x1b7189206543a0000a95612470b830000a956124b0783 = true} := ⟨(), by decide +kernel⟩
private def L1_1_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 1) 0x1056b7190324a8001056b3190724a8000fb35190748a62000eb9278605a431000da749138b0256000cba2650497318000eb9258607a431000da74b13890256000cba2950467318000972594018a3b60008b5419a2738060008b5479a21380600074b753926a810000eb92786054a31000da749138b2056000cba2650493718000bb216340975a8000aba984510736200061052b376a4890005ba27193658400004b463a0158729000eb92586074a31000da74b13892056000cba2950463718000bb219340675a8000aba904518736200061056b372a4890005ba26193758400004b465a01387290009725940183ab60008b5419a2783060008b5479a21830600074b7539268a1000061052b3764a890005ba27193685400004b463a015782900061056b3724a890005ba26193785400004b465a01378290003b2354769a80100020b79314a586200020b7a31495862 = true} := ⟨(), by decide +kernel⟩
private def L1_2_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 2) 0x1e3b658709a214001b39a8b25610740020830ba24651790015672a93450b18001e36b58709a214001b3a98b25610740020803ba24651790015627a93450b18001b39a8b5261074001b3a98b52610740016756b92341a080020830ba42651790015672a94350b180020803ba42651790015627a94350b180016756b93241a080013a0376b2984150013a3076b29841500117892b0a61354001fb3974816a052001fba4798163052002306375b28941a001909748a2b5136001fb3974186a0520021b738a06124590020803b5246a1790017b59018a74362001fba47918630520021b738a601245900208a5b324601790017b41098a753620023063752b8941a0019097482ab51360020803b5426a1790017b5901a87436200208a5b342601790017b4109a8753620013a0378b2964150022b01852a739460013a6873b2904150012b742a0593681001fb9374816a052001fb4a798163052002303675b28941a001907948a2b5136001fb9374186a0520021b378a06124590020830b5246a1790017b95018a74362001fb4a7918630520021b378a6012459002085ab324601790017b14098a753620023036752b8941a0019079482ab51360020830b5426a1790017b9501a874362002085ab342601790017b1409a8753620013a3078b2964150022b10852a739460013a8673b2904150012b472a0593681001fba4738169052001fb4a738169052001c0915ba872364001b39a81256b0740021b3782061a459001b3b18a5269074001ab96301725a84001b3a981256b0740021b7382061a459001b31b8a5269074001ab69301725a84001e38a5b7096214001e3a85b7096214001db569028431a70016756b13249a0800208a5b042631790017b4105a879362002085ab042631790017b1405a8793620015690a24357b180015609a24357b180014b9a034628517001fba4731869052001fb4a731869052001c0915b8a72364001b39a81526b0740021b3782601a459001b3b18a2569074001ab96307125a84001b3a981526b0740021b7382601a459001b31b8a2569074001ab69307125a84001e38a56709b214001e3a856709b214001db569328401a70016756b12349a0800208a5b024631790017b41058a79362002085ab024631790017b14058a793620015690a23457b180015609a23457b180014b9a036428517001fb937a8164052001c02b59a871364001fb397a8164052001c0b259a871364001c09152a87b364001909745a2b8136001907945a2b81360018954a063172b8001fb937a1864052001c02b598a71364001e3b65a7098214001db039528461a7001b3b189526a074001ab96351720a840015672a03459b180017b95048a713620016791b52346a080014b8309642a517001fb397a1864052001c0b2598a71364001e36b5a7098214001db309528461a7001b31b89526a074001ab69351720a840015627a03459b180017b59048a713620016719b52346a080014b3809642a517001c091528a7b364001b3b189256a074001ab96357120a84001b31b89256a074001ab69357120a840015690a73452b180015609a73452b180014b9a0864235170019097452ab81360019079452ab81360018954a036172b80015672a04359b180017b9504a8713620016791b53246a080014b8309462a5170015627a04359b180017b5904a8713620016719b53246a080014b3809462a5170015690a74352b180015609a74352b180014b9a0846235170011789210a6b3540013a6870b2934150012b7423059a6810013a8670b2934150012b4723059a68100117b1280a69354001171b280a69354 = true} := ⟨(), by decide +kernel⟩
private def L1_3_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 3) 0x2789031742b65a0026ba50948317620025b3812407a6590025b3812467a05900245703a649b281 = true} := ⟨(), by decide +kernel⟩
private def L1_4_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 4) 0x34971243b58a6000334968051732ba0032b06874a3951200334968015732ba0032b0687a439512002f328567ab4091002f32856a7b4091002eb165208a3749003349680517a2b30032b06874a32519003123645179a80b0030ba2768043159002db649301a2875002c182b0579a346002bba2014958763003349680157a2b30032b0687a432519003123645179b80a0030ba2760843159002db649310a2875002c182b0759a346002bba2019458763002f328567ab1094002f32856a7b1094002eb165208a9743002db649301a5872002c182b0579634a002bba2014953768002db649310a5872002c182b0759634a002bba2019453768002a3086142b9a570029b8139a7206540029b81397a20654002892856ba07134 = true} := ⟨(), by decide +kernel⟩
private def L1_5_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 5) 0x3b957136480ba20038b12860935a74003b957136a80b42003851284093ba76003c56204938ab17003851284073ba960038b12860735a9400363b946a810257003942637b81a509003b357196482ba0003a6b814279a053003b357126489ba0003a6b81a27940530038412850736a9b0038412860735a9b00370163985a24b7003b957106483ba20038b12850936a74003b957106a83b4200385128b0934a760038b12850736a9400385128b0734a96003c5620a9384b1700363b940a816257003b357196a82b400038412850936a7b003b357126a89b40003a6b81a2594073003942637b01a589003a6b814259a0730038412860935a7b0037016398ba2457003a4b816279305a003a4b813279605a0037716398ba245000386128b0934a75003972634b81950a003a4b813259607a0037916378ba0452003a4b816259307a003972634b01958a003861284093ba750037916308ba745200386128b0734a9500366b943a817250003861284073ba9500379163085a74b200377163985a24b000379163785a04b200366b947a813250003546b25891370a = true} := ⟨(), by decide +kernel⟩
private def L1_6_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 6) 0x489372b06a14580047b6029537184a0047b6029735184a004602379a16b4850045ba05962847130044350b98a217460043ba08163457920042b3186572a0490041ba93580217460044350b92a817460043ba08143657920042b3186275a0490041ba93520817460040b18a42760935003f4a2917b36085003eba9063847152003f4a2913b76085003eba9064837152003db56813a27940 = true} := ⟨(), by decide +kernel⟩
private def L1_7_g3b : {_u : Unit // level T2_g3b 128 93 (item T1_g3b 92 7) 0x5c0324698a75b1005b5381a9024b76005c0324968a75b1005b53819a024b76005b52819a034b76005b5281a9034b76005a72b564a9083100516480a31b79250054906a45127b380052b8426a1530970054906a54127b380052b842a61530970053b7201589a6340053b7205189a6340050b31a95687042005940ba893675120056102786453ab9005946ba893075120057b190a52647380058731b2a0694580057b690a52147380056152786403ab90055b6a519408237005940ba983675120056102768453ab9005946ba983075120057b1905a2647380058731ba20694580057b6905a2147380056152768403ab90055b6a5914082370054926a45107b380053b9201587a6340054926a54107b380052b542a61830970053b9205187a6340052b5426a18309700516b80a31479250050b81a95637042004e4239ba756810004e4239ab756810004a658721b094a3004d5920a647183b004fb7a032896514004e4539ab726810004bb2875314a960004d59206a47183b004fb9a032876514004e4539ba726810004bb2873514a960004d5720a649183b004c573418a092b6004d57206a49183b004bb4873512a960004c573481a092b6004bb4875312a960004a608721b594a30049b13692a45087 = true} := ⟨(), by decide +kernel⟩
theorem dead1_g3b : ∀ i < 8, Dead (item T1_g3b 92 i) := by
  intro i hi
  interval_cases i
  · exact level_ok dead2_g3b L1_0_g3b.2
  · exact level_ok dead2_g3b L1_1_g3b.2
  · exact level_ok dead2_g3b L1_2_g3b.2
  · exact level_ok dead2_g3b L1_3_g3b.2
  · exact level_ok dead2_g3b L1_4_g3b.2
  · exact level_ok dead2_g3b L1_5_g3b.2
  · exact level_ok dead2_g3b L1_6_g3b.2
  · exact level_ok dead2_g3b L1_7_g3b.2
private def L0_0_g3b : {_u : Unit // level T1_g3b 92 8 G3b 0x7b4a9176058230006ba932460815700050b37815a46290004ba03165298470003ba980251746300050b37815a64290004ba03165289470003ba98025147630002b379a56410280001ba93248501760000ba9874231650 = true} := ⟨(), by decide +kernel⟩
theorem dead_g3b : Dead G3b := level_ok dead1_g3b L0_0_g3b.2
end C00Large1
end

section
open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Assign Paint Proper Triples Pairs PairDegree csz cblk pd remaining nb used ac td rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hWeq SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  suba2_swap_add_r5 suba2_edge_cov SubA2Frame.hi03 SubA2Frame.hi13 SubA2Frame.hi23
  SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw34 qdM
  suba2_used_x suba2_f_pair_rdeg_ge5 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid Circumstances.noSix
  Circumstances.frame Circumstances.core Circumstances.nonemptyColors Circumstances.minimal
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.coverage
  colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private Y F O W W34 w0 w1 w2 i0 i1 i2 i3 use0 wCount yCount coverageSize countsMatch low c0Outside_le
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

namespace C00Large1

theorem sys_D (D : Circumstances) (h : oneQuadThirteen D) : Sys (Triples (Circumstances.M D)) := by
  have hL : ∀ b ∈ Triples (Circumstances.M D), b ∈ Circumstances.L D := fun b hb =>
    QuadCore.subset (Circumstances.core D) (mem_filter.mp hb).1
  refine ⟨fun b hb => ?_, fun b hb b' hb' i j hij h1 h2 h3 h4 => ?_, h.1.le⟩
  · have h3 := (mem_filter.mp hb).2
    have h4 := QuadFrame.maxSize (Circumstances.frame D) b (hL b hb)
    omega
  · by_contra hne
    have h5 := QuadFrame.linear (Circumstances.frame D) b (hL b hb) b' (hL b' hb') hne
    exact hij (card_le_one.mp h5 i (mem_inter.mpr ⟨h1, h3⟩) j (mem_inter.mpr ⟨h2, h4⟩))

theorem noCol (D : Circumstances) : ¬ Col (Triples (Circumstances.M D)) := by
  rintro ⟨c, h1, h2⟩
  refine Circumstances.noSix D ⟨fun T => ⟨c T.1, h1 T.1 T.2⟩, fun a b hab hne he => ?_⟩
  have h3 := h2 a.1 a.2 b.1 b.2 (fun e => hab (Subtype.ext e)) (congrArg Fin.val he)
  exact (not_disjoint_iff_nonempty_inter.mpr hne) h3

theorem bound_D (D : Circumstances) (v : Fin 12) :
    pd (Circumstances.M D) v + 2 * td (Circumstances.M D) v ≤ 11 :=
  d_bound (Circumstances.core D) v

theorem Tx_D (D : Circumstances) : (SubA2Frame.Tx (Circumstances.labels D)).1 ∈ Triples (Circumstances.M D) ∧
    (SubA2Frame.Tx (Circumstances.labels D)).1.card = 3 ∧ Circumstances.x D ∈ (SubA2Frame.Tx (Circumstances.labels D)).1 ∧
    ∀ b ∈ Triples (Circumstances.M D), Circumstances.x D ∈ b → b = (SubA2Frame.Tx (Circumstances.labels D)).1 := by
  have h1 := (SubA2Frame.Tx (Circumstances.labels D)).2
  have hx : Circumstances.x D ∈ (SubA2Frame.Tx (Circumstances.labels D)).1 := by
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]; simp
  refine ⟨h1, ?_, hx, fun b hb hxb => ?_⟩
  · rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    have hx3 := (SubA2Frame.hw3x (Circumstances.labels D)).symm
    have hx4 := (SubA2Frame.hw4x (Circumstances.labels D)).symm
    simp [hx3, hx4, SubA2Frame.hw34 (Circumstances.labels D)]
  · have h2 : td (Circumstances.M D) (Circumstances.x D) = 1 := Circumstances.oneLarge D
    exact card_le_one.mp h2.le b (mem_filter.mpr ⟨hb, hxb⟩) _ (mem_filter.mpr ⟨h1, hx⟩)

theorem W34_D (D : Circumstances) (h : oneQuadThirteen D) {v : Fin 12} (hv : v ∈ W34 D)
    (ht : td (Circumstances.M D) v ≤ 2) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := Tx_D D
  have hvT : v ∈ (SubA2Frame.Tx (Circumstances.labels D)).1 := by
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]; exact mem_insert_of_mem hv
  have hvx : v ≠ Circumstances.x D := by
    rcases mem_insert.mp hv with e | e
    · rw [e]; exact SubA2Frame.hw3x (Circumstances.labels D)
    · rw [mem_singleton.mp e]; exact SubA2Frame.hw4x (Circumstances.labels D)
  exact noCol D (P2_ok dead_p2a dead_p2b dead_p2c (sys_D D h) h.2 h.1 (fun w => by
    have h5 := bound_D D w
    have h6 : td (Circumstances.M D) w ≤ 5 := by omega
    exact h6) h1 h2 h3 hvT hvx h4 ht)

theorem F_not {D : Circumstances} {f : Fin 7} (hf : f ∈ F D) :
    f ∉ used (Circumstances.c D) (Circumstances.A D) (Circumstances.x D) := by
  rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
    (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
  simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
  tauto

theorem fpair_D (D : Circumstances) {f : Fin 7} (hf : f ∈ F D) {y z : Fin 12} (hy : y ∈ Y D)
    (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) :
    5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) z ∧ z ≠ Circumstances.x D ∧
      rdeg (Circumstances.M D) (Circumstances.A D) z + ac (Circumstances.A D) z = pd (Circumstances.M D) z ∧
      1 ≤ ac (Circumstances.A D) z := by
  have hzx : z ≠ Circumstances.x D := fun hz => F_not hf (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [hz], rfl⟩))
  exact ⟨suba2_f_pair_rdeg_ge5 (Circumstances.valid D) (Circumstances.minimal D) hzx.symm
    (Circumstances.residualSix D) (mem_nb.mp hy) hp (F_not hf), hzx, residual_split (Circumstances.valid D) z,
    card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, by simp⟩⟩⟩

theorem no34 (D : Circumstances) (h : oneQuadThirteen D) {f : Fin 7} (hf : f ∈ F D) {y z : Fin 12} (hy : y ∈ Y D)
    (hz : z ∈ W34 D) (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) : False := by
  obtain ⟨h1, _, h2, h3⟩ := fpair_D D hf hy hp
  have h4 := bound_D D z
  exact W34_D D h hz (by omega)

theorem split_WY (D : Circumstances) {z : Fin 12} (hzx : z ≠ Circumstances.x D) (hzY : z ∉ Y D) : z ∈ W D ∨ z ∈ W34 D := by
  have hz : z ∈ univ \ insert (Circumstances.x D) (Y D) := mem_sdiff.mpr ⟨mem_univ _, by simp [hzx, hzY]⟩
  rw [SubA2Frame.hWeq (Circumstances.labels D)] at hz
  simp only [W, W34, w0, w1, w2, mem_insert, mem_singleton] at hz ⊢
  tauto

theorem W_D (D : Circumstances) {z : Fin 12} (hz : z ∈ W D) : z ∉ Y D ∧ z ≠ Circumstances.x D ∧
    z ∉ (SubA2Frame.Tx (Circumstances.labels D)).1 ∧ ∃ o ∈ O D, (({Circumstances.x D, z} : Finset (Fin 12)), o) ∈ Circumstances.A D := by
  have h0 : z ∈ univ \ insert (Circumstances.x D) (Y D) := by
    rw [SubA2Frame.hWeq (Circumstances.labels D)]
    simp only [W, w0, w1, w2, mem_insert, mem_singleton] at hz ⊢
    tauto
  have h1 := (mem_sdiff.mp h0).2
  rw [mem_insert, not_or] at h1
  refine ⟨h1.2, h1.1, ?_, ?_⟩
  · rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨h1.1, ?_⟩
    rcases (show z = w0 D ∨ z = w1 D ∨ z = w2 D by simpa only [W, mem_insert, mem_singleton] using hz) with rfl | rfl | rfl
    · exact ⟨SubA2Frame.hw03 (Circumstances.labels D), SubA2Frame.hw04 (Circumstances.labels D)⟩
    · exact ⟨SubA2Frame.hw13 (Circumstances.labels D), SubA2Frame.hw14 (Circumstances.labels D)⟩
    · exact ⟨SubA2Frame.hw23 (Circumstances.labels D), SubA2Frame.hw24 (Circumstances.labels D)⟩
  · rcases (show z = w0 D ∨ z = w1 D ∨ z = w2 D by simpa only [W, mem_insert, mem_singleton] using hz) with rfl | rfl | rfl
    · exact ⟨i0 D, by simp [O], SubA2Frame.hp0 (Circumstances.labels D)⟩
    · exact ⟨i1 D, by simp [O], SubA2Frame.hp1 (Circumstances.labels D)⟩
    · exact ⟨i2 D, by simp [O], SubA2Frame.hp2 (Circumstances.labels D)⟩

/-- With three outer uses of the color of the block through `x`, the far end of a free pair sees this color. -/
theorem see0 (D : Circumstances) (hwy : wCount D + yCount D = 3) {f : Fin 7} (hf : f ∈ F D)
    {y z : Fin 12} (hy : y ∈ Y D) (hzY : z ∉ Y D) (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) : use0 D z := by
  by_contra hzNo
  obtain ⟨hz5, hzx, _, _⟩ := fpair_D D hf hy hp
  have hA := Circumstances.valid D
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset (Fin 7)) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hxyNe : Circumstances.x D ≠ y := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1
  let N := nb (remaining (Circumstances.M D) (Circumstances.A D)) z
  have hN : N.card = rdeg (Circumstances.M D) (Circumstances.A D) z :=
    nb_card (E := remaining (Circumstances.M D) (Circumstances.A D)) (fun e he => pair2 (mem_sdiff.mp he).1) z
  have hsub : N ⊆ (univ : Finset (Fin 12)).filter (fun v => v ≠ Circumstances.x D ∧ use0 D v) := by
    intro v hv
    have hr : ({z, v} : Finset (Fin 12)) ∈ remaining (Circumstances.M D) (Circumstances.A D) := mem_nb.mp hv
    refine mem_filter.mpr ⟨mem_univ _, fun he => hzY (mem_nb.mpr ?_),
      (suba2_edge_cov hA (Circumstances.minimal D) hr (i3 D)).resolve_left hzNo⟩
    rw [he, Finset.pair_comm z] at hr; exact hr
  have hcap := c0Outside_le D hwy
  by_cases hzEq : rdeg (Circumstances.M D) (Circumstances.A D) z = 5
  · have hyYes : use0 D y :=
      suba2_swap_add_r5 (Circumstances.proper D) hA (Circumstances.minimal D)
        (Circumstances.residualSix D) (Circumstances.assignedThree D)
        (Circumstances.oneLarge D) (Circumstances.labels D) hy hf' hzEq
        (by simpa only [Finset.pair_comm z y] using hp) hzNo
    have hNy : y ∉ N := fun h =>
      (mem_sdiff.mp (mem_nb.mp h)).2 (mem_image.mpr ⟨_, hp, Finset.pair_comm _ _⟩)
    have hc := card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ y, hxyNe.symm, hyYes⟩) hsub)
    rw [card_insert_of_notMem hNy, hN] at hc
    omega
  · have hc := card_le_card hsub
    omega

open private ai pc tc phi Valid from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-- A point outside the block through `x` lies on at least two large blocks. -/
theorem td2 (D : Circumstances) (h : oneQuadThirteen D) {v : Fin 12} (hvT : v ∉ (SubA2Frame.Tx (Circumstances.labels D)).1) :
    2 ≤ td (Circumstances.M D) v := by
  obtain ⟨h1, h2, h3, h4⟩ := Tx_D D
  by_contra hlt
  rcases Nat.eq_zero_or_pos (td (Circumstances.M D) v) with h0 | h0
  · refine noCol D (G0_ok dead_g0 (sys_D D h) h.2 h.1 h1 h2 h3 hvT h4 (fun b hb hvb => ?_))
    have h5 : b ∈ (Triples (Circumstances.M D)).filter (fun e => v ∈ e) := mem_filter.mpr ⟨hb, hvb⟩
    have h6 : 0 < ((Triples (Circumstances.M D)).filter (fun e => v ∈ e)).card := card_pos.mpr ⟨b, h5⟩
    change ((Triples (Circumstances.M D)).filter (fun e => v ∈ e)).card = 0 at h0
    omega
  · have ht : ((Triples (Circumstances.M D)).filter (fun e => v ∈ e)).card = 1 := by
      change 0 < ((Triples (Circumstances.M D)).filter (fun e => v ∈ e)).card at h0
      change ¬ 2 ≤ ((Triples (Circumstances.M D)).filter (fun e => v ∈ e)).card at hlt
      omega
    obtain ⟨B, hB⟩ := card_eq_one.mp ht
    have hB1 : B ∈ (Triples (Circumstances.M D)).filter (fun e => v ∈ e) := by rw [hB]; simp
    obtain ⟨hBM, hvB⟩ := mem_filter.mp hB1
    have hv : ∀ b ∈ Triples (Circumstances.M D), v ∈ b → b = B := fun b hb hvb => by
      have : b ∈ (Triples (Circumstances.M D)).filter (fun e => v ∈ e) := mem_filter.mpr ⟨hb, hvb⟩
      rw [hB] at this; exact mem_singleton.mp this
    rcases (sys_D D h).card B hBM with h5 | h5
    · exact noCol D (G1_ok dead_g1a dead_g1b (sys_D D h) h.2 h.1 h1 hBM h3 hvT hvB h2 h5 h4 hv)
    · exact noCol D (G3_ok dead_g3a dead_g3b (sys_D D h) h.2 h.1 h1 hBM h3 hvT hvB h2 h5 h4 hv)

theorem tight (D : Circumstances) (h : oneQuadThirteen D) {v : Fin 12} (hvT : v ∉ (SubA2Frame.Tx (Circumstances.labels D)).1)
    (h5 : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v)
    (h4 : 4 ≤ (used (Circumstances.c D) (Circumstances.A D) v).card) :
    td (Circumstances.M D) v = 2 ∧ ac (Circumstances.A D) v = 2 ∧ rdeg (Circumstances.M D) (Circumstances.A D) v = 5 ∧
      (used (Circumstances.c D) (Circumstances.A D) v).card = 4 := by
  have h1 := td2 D h hvT
  have h2 := bound_D D v
  have h3 := residual_split (Circumstances.valid D) v
  rw [used_card (Circumstances.proper D) (Circumstances.valid D)] at h4 ⊢
  omega

theorem Y_T (D : Circumstances) {y : Fin 12} (hy : y ∈ Y D) : y ∉ (SubA2Frame.Tx (Circumstances.labels D)).1 := by
  have hw : ∀ w ∈ ({SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)} : Finset (Fin 12)), w ∉ Y D := by
    intro w hw hY
    have h1 : w ∈ univ \ insert (Circumstances.x D) (Y D) := by
      rw [SubA2Frame.hWeq (Circumstances.labels D)]
      simp only [mem_insert, mem_singleton] at hw ⊢
      tauto
    exact (mem_sdiff.mp h1).2 (mem_insert_of_mem hY)
  rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
  intro h
  rcases mem_insert.mp h with e | h
  · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1 e.symm
  · exact hw y h hy

theorem full_Y (D : Circumstances) {y : Fin 12} (hy : y ∈ Y D) : F D ⊆ used (Circumstances.c D) (Circumstances.A D) y := fun f hf =>
  (suba2_edge_cov (Circumstances.valid D) (Circumstances.minimal D) (mem_nb.mp hy) f).resolve_left (F_not hf)

theorem full_W (D : Circumstances) {z : Fin 12} (hzx : z ≠ Circumstances.x D) {o : Fin 7}
    (hpo : (({Circumstances.x D, z} : Finset (Fin 12)), o) ∈ Circumstances.A D) :
    insert o (F D) ⊆ used (Circumstances.c D) (Circumstances.A D) z := by
  intro g hg
  rcases mem_insert.mp hg with rfl | hg
  · exact mem_union_right _ (mem_pc.mpr ⟨_, hpo, by simp, rfl⟩)
  · exact Circumstances.coverage D (Circumstances.A D) (Circumstances.valid D) (Circumstances.minimal D) (Circumstances.x D)
      (Circumstances.residualSix D) (Circumstances.assignedThree D) (Circumstances.oneLarge D) _ hpo (by simp) z (by simp) hzx g (F_not hg)

theorem O_F {D : Circumstances} {o : Fin 7} (ho : o ∈ O D) : o ∉ F D := fun hF => (mem_sdiff.mp hF).2 (mem_insert_of_mem ho)
theorem i3_F (D : Circumstances) : i3 D ∉ F D := fun hF => (mem_sdiff.mp hF).2 (mem_insert_self _ _)
theorem i3_O (D : Circumstances) : i3 D ∉ O D := by
  simp only [O, mem_insert, mem_singleton, not_or]
  exact ⟨(SubA2Frame.hi03 (Circumstances.labels D)).symm, (SubA2Frame.hi13 (Circumstances.labels D)).symm,
    (SubA2Frame.hi23 (Circumstances.labels D)).symm⟩
theorem F_card (D : Circumstances) : (F D).card = 3 := by
  have h1 : (insert (i3 D) (O D)).card = 4 := by
    rw [card_insert_of_notMem (i3_O D)]
    have : (O D).card = 3 := card_eq_three.mpr ⟨i0 D, i1 D, i2 D, SubA2Frame.hi01 (Circumstances.labels D),
      SubA2Frame.hi02 (Circumstances.labels D), SubA2Frame.hi12 (Circumstances.labels D), rfl⟩
    omega
  change (univ \ insert (i3 D) (O D)).card = 3
  rw [card_sdiff_of_subset (subset_univ _), h1, card_univ, Fintype.card_fin]

/-- Two assigned pairs with one color and a common point are equal. -/
theorem same_pair (D : Circumstances) {p q : Finset (Fin 12) × Fin 7} (hp : p ∈ Circumstances.A D) (hq : q ∈ Circumstances.A D)
    (hc : p.2 = q.2) {v : Fin 12} (h1 : v ∈ p.1) (h2 : v ∈ q.1) : p = q := by
  by_contra hne
  exact disjoint_left.mp (((Circumstances.valid D).2 p hp q hq hne).2 hc) h1 h2
theorem same_far (D : Circumstances) {a b v : Fin 12} {i j : Fin 7} (hp : (({a, v} : Finset (Fin 12)), i) ∈ Circumstances.A D)
    (hq : (({b, v} : Finset (Fin 12)), j) ∈ Circumstances.A D) (he : (({a, v} : Finset (Fin 12)), i) = ({b, v}, j)) : a = b ∧ i = j := by
  have hav := mem_pair_ne ((Circumstances.valid D).1 _ hp).1
  have h1 : a ∈ ({b, v} : Finset (Fin 12)) := by rw [← (Prod.mk.inj he).1]; simp
  exact ⟨by simpa [hav] using h1, (Prod.mk.inj he).2⟩

/-- The far end of a free pair sees the free colors and one other color, and has two assigned pairs. -/
theorem good (D : Circumstances) (h : oneQuadThirteen D) {f : Fin 7} (hf : f ∈ F D) {y v : Fin 12} (hy : y ∈ Y D)
    (hp : (({y, v} : Finset (Fin 12)), f) ∈ Circumstances.A D) : v ∈ W D ∧ ac (Circumstances.A D) v = 2 ∧
      rdeg (Circumstances.M D) (Circumstances.A D) v = 5 ∧ ∃ o ∈ O D, (({Circumstances.x D, v} : Finset (Fin 12)), o) ∈ Circumstances.A D ∧
        used (Circumstances.c D) (Circumstances.A D) v = insert o (F D) := by
  have hvY : v ∉ Y D := fun hv => C00TwoHighVertices.no_yy_free D h hf hy hv hp
  obtain ⟨h5, hvx, _, _⟩ := fpair_D D hf hy hp
  have hvW : v ∈ W D := (split_WY D hvx hvY).resolve_right (fun hW => no34 D h hf hy hW hp)
  obtain ⟨_, _, hvT, o, ho, hpo⟩ := W_D D hvW
  have hsub := full_W D hvx hpo
  have hc4 : (insert o (F D)).card = 4 := by rw [card_insert_of_notMem (O_F ho), F_card]
  obtain ⟨_, t2, t3, t4⟩ := tight D h hvT h5 (hc4 ▸ card_le_card hsub)
  exact ⟨hvW, t2, t3, o, ho, hpo, (eq_of_subset_of_card_le hsub (by omega)).symm⟩

/-- A good point has only one free pair. -/
theorem good_uniq (D : Circumstances) (h : oneQuadThirteen D) {f g : Fin 7} (hf : f ∈ F D) (hg : g ∈ F D) {y v : Fin 12} (hy : y ∈ Y D)
    (hp : (({y, v} : Finset (Fin 12)), f) ∈ Circumstances.A D) {t : Fin 12}
    (hq : (({t, v} : Finset (Fin 12)), g) ∈ Circumstances.A D) : t = y ∧ g = f := by
  obtain ⟨_, h2, _, o, ho, hpo, _⟩ := good D h hf hy hp
  by_contra hne
  have h1 : (({y, v} : Finset (Fin 12)), f) ≠ ({t, v}, g) := fun e =>
    hne ⟨(same_far D hp hq e).1.symm, (same_far D hp hq e).2.symm⟩
  have h3 : (({Circumstances.x D, v} : Finset (Fin 12)), o) ≠ ({y, v}, f) := fun e => O_F ho ((Prod.mk.inj e).2 ▸ hf)
  have h4 : (({Circumstances.x D, v} : Finset (Fin 12)), o) ≠ ({t, v}, g) := fun e => O_F ho ((Prod.mk.inj e).2 ▸ hg)
  have h5 : ({(({Circumstances.x D, v} : Finset (Fin 12)), o), ({y, v}, f), ({t, v}, g)} : Finset (Finset (Fin 12) × Fin 7)) ⊆
      ai (Circumstances.A D) v := by
    intro p hp'
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hpo, by simp⟩
    · exact mem_filter.mpr ⟨hp, by simp⟩
    · exact mem_filter.mpr ⟨hq, by simp⟩
  have h6 := card_le_card h5
  rw [card_eq_three.mpr ⟨_, _, _, h3, h4, h1, rfl⟩] at h6
  change (ai (Circumstances.A D) v).card = 2 at h2
  omega

noncomputable def Gd (D : Circumstances) : Finset (Fin 12) :=
  univ.filter fun v => ∃ f ∈ F D, ∃ y ∈ Y D, (({y, v} : Finset (Fin 12)), f) ∈ Circumstances.A D
noncomputable def Af (D : Circumstances) (f : Fin 7) : Finset (Fin 12) :=
  univ.filter fun v => ∃ y ∈ Y D, (({y, v} : Finset (Fin 12)), f) ∈ Circumstances.A D
/-- The points which serve the color `i`. -/
noncomputable def Srv (D : Circumstances) (i : Fin 7) : Finset (Fin 12) :=
  univ.filter fun v => v ∈ Y D ∧ used (Circumstances.c D) (Circumstances.A D) v = insert i (F D) ∧
    ∃ f ∈ F D, ∃ t, (({v, t} : Finset (Fin 12)), f) ∈ Circumstances.A D
noncomputable def Cov (D : Circumstances) (i : Fin 7) : Finset (Fin 12) := univ.filter fun v => i ∈ tc (Circumstances.c D) v
theorem mem_Cov {D : Circumstances} {i : Fin 7} {v : Fin 12} (h : i ∈ tc (Circumstances.c D) v) : v ∈ Cov D i :=
  mem_filter.mpr ⟨mem_univ v, h⟩
noncomputable def qd (D : Circumstances) (i : Fin 7) : ℕ := ((cblk (Circumstances.c D) i).filter fun T => T.1.card = 4).card

theorem card_partner (D : Circumstances) (i : Fin 7) (U R : Finset (Fin 12))
    (h : ∀ u ∈ U, ∃ v ∈ R, (({u, v} : Finset (Fin 12)), i) ∈ Circumstances.A D) : U.card ≤ R.card := by
  refine card_le_card_of_forall_subsingleton (fun u v => (({u, v} : Finset (Fin 12)), i) ∈ Circumstances.A D) h ?_
  rintro v _ a ⟨_, ha⟩ b ⟨_, hb⟩
  exact (same_far D ha hb (same_pair D ha hb rfl (v := v) (by simp) (by simp))).1

theorem Cov_le (D : Circumstances) (h : oneQuadThirteen D) (i : Fin 7) : (Cov D i).card ≤ 3 * csz (Circumstances.c D) i + qd D i := by
  have h1 : Cov D i ⊆ (cblk (Circumstances.c D) i).biUnion (fun T => T.1) := by
    intro v hv
    obtain ⟨T, hT, hc⟩ := mem_tc.mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hc⟩, hT⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  have h2 : ∀ T ∈ cblk (Circumstances.c D) i, T.1.card = 3 + if T.1.card = 4 then 1 else 0 := fun T _ => by
    rcases (sys_D D h).card T.1 T.2 with e | e <;> rw [e] <;> rfl
  rw [sum_congr rfl h2, sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, mul_comm]
  exact le_refl _

theorem sum_csz (D : Circumstances) (h : oneQuadThirteen D) : ∑ i, csz (Circumstances.c D) i = 13 := by
  rw [← h.2, ← card_attach]
  exact (card_eq_sum_card_fiberwise (f := Circumstances.c D) (fun _ _ => mem_coe.mpr (mem_univ _))).symm
theorem sum_qd (D : Circumstances) (h : oneQuadThirteen D) : ∑ i, qd D i = 1 := by
  have h1 : ((Triples (Circumstances.M D)).attach.filter fun T => T.1.card = 4).card = 1 := by
    rw [← h.1]
    refine card_bij (fun T _ => T.1) (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩) (fun a _ b _ e => Subtype.ext e)
      (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
  rw [← h1, card_eq_sum_card_fiberwise (f := Circumstances.c D) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  unfold qd cblk
  rw [filter_filter, filter_filter]
  exact congrArg card (filter_congr fun _ _ => and_comm)
theorem sum_split (D : Circumstances) (g : Fin 7 → ℕ) : ∑ i, g i = g (i3 D) + (g (i0 D) + g (i1 D) + g (i2 D)) + ∑ i ∈ F D, g i := by
  have h1 : (∑ i ∈ F D, g i) + ∑ i ∈ insert (i3 D) (O D), g i = ∑ i, g i := sum_sdiff (subset_univ _)
  have h2 : ∑ i ∈ O D, g i = g (i0 D) + (g (i1 D) + g (i2 D)) := by
    rw [show O D = {i0 D, i1 D, i2 D} from rfl,
      sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨SubA2Frame.hi01 (Circumstances.labels D), SubA2Frame.hi02 (Circumstances.labels D)⟩),
      sum_pair (SubA2Frame.hi12 (Circumstances.labels D))]
  rw [sum_insert (i3_O D), h2] at h1
  omega

theorem Y_card (D : Circumstances) : (Y D).card = 6 :=
  (nb_card (E := remaining (Circumstances.M D) (Circumstances.A D)) (fun e he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)

/-- The blocks with a free color cover most of `Y` and most good points. -/
theorem F_bound (D : Circumstances) (h : oneQuadThirteen D) {f : Fin 7} (hf : f ∈ F D) :
    6 + (Gd D).card ≤ (Cov D f).card + 2 * (Af D f).card := by
  have hdis : Disjoint (Y D) (Gd D) := by
    rw [disjoint_left]; intro v hv hG
    obtain ⟨_, g, hg, y, hy, hp⟩ := mem_filter.mp hG
    exact (W_D D (good D h hg hy hp).1).1 hv
  have h1 : (Y D \ Cov D f).card ≤ (Af D f).card := by
    refine card_partner D f _ _ fun y hy => ?_
    obtain ⟨hyY, hyC⟩ := mem_sdiff.mp hy
    rcases mem_union.mp (full_Y D hyY hf) with ht | hp
    · exact absurd (mem_Cov ht) hyC
    · obtain ⟨q, hq, hyq, hqf⟩ := mem_pc.mp hp
      obtain ⟨t, ht⟩ := two_in (pair2 ((Circumstances.valid D).1 _ hq).1) hyq
      have hq' : (({y, t} : Finset (Fin 12)), f) ∈ Circumstances.A D := by rw [← ht.2, ← hqf]; exact hq
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, y, hyY, hq'⟩, hq'⟩
  have h2 : Gd D \ Cov D f ⊆ Af D f := by
    intro v hv
    obtain ⟨hvG, hvC⟩ := mem_sdiff.mp hv
    obtain ⟨_, g, hg, y, hy, hp⟩ := mem_filter.mp hvG
    obtain ⟨_, _, _, o, ho, hpo, hu⟩ := good D h hg hy hp
    have hfu : f ∈ used (Circumstances.c D) (Circumstances.A D) v := by rw [hu]; exact mem_insert_of_mem hf
    rcases mem_union.mp hfu with ht | hp'
    · exact absurd (mem_Cov ht) hvC
    · obtain ⟨q, hq, hvq, hqf⟩ := mem_pc.mp hp'
      obtain ⟨t, ht⟩ := two_in (pair2 ((Circumstances.valid D).1 _ hq).1) hvq
      have hq' : (({t, v} : Finset (Fin 12)), f) ∈ Circumstances.A D := by rw [Finset.pair_comm, ← ht.2, ← hqf]; exact hq
      obtain ⟨_, rfl⟩ := good_uniq D h hg hf hy hp hq'
      exact mem_filter.mpr ⟨mem_univ _, y, hy, hp⟩
  have h3 := card_le_card h2
  have h4 : (Y D ∪ Gd D).card = 6 + (Gd D).card := by rw [card_union_of_disjoint hdis, Y_card]
  have h5 : Y D ∪ Gd D ⊆ Cov D f ∪ ((Y D \ Cov D f) ∪ (Gd D \ Cov D f)) := by
    intro v hv
    by_cases hc : v ∈ Cov D f
    · exact mem_union_left _ hc
    · refine mem_union_right _ ?_
      rcases mem_union.mp hv with hv | hv
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hc⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, hc⟩)
  have h6 := card_le_card h5
  have h7 := card_union_le (Cov D f) ((Y D \ Cov D f) ∪ (Gd D \ Cov D f))
  have h8 := card_union_le (Y D \ Cov D f) (Gd D \ Cov D f)
  omega

theorem sum_Af (D : Circumstances) (h : oneQuadThirteen D) : ∑ f ∈ F D, (Af D f).card ≤ (Gd D).card := by
  have hd : Set.PairwiseDisjoint (↑(F D) : Set (Fin 7)) (Af D) := by
    intro f hf g hg hne
    change Disjoint _ _
    rw [disjoint_left]; intro v hv hv'
    obtain ⟨_, y, hy, hp⟩ := mem_filter.mp hv
    obtain ⟨_, t, _, hq⟩ := mem_filter.mp hv'
    exact hne (good_uniq D h (mem_coe.mp hf) (mem_coe.mp hg) hy hp hq).2.symm
  rw [← card_biUnion hd]
  refine card_le_card fun v hv => ?_
  obtain ⟨f, hf, hv⟩ := mem_biUnion.mp hv
  obtain ⟨_, y, hy, hp⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_univ _, f, hf, y, hy, hp⟩

theorem sum_Srv (D : Circumstances) (h : oneQuadThirteen D) : ∑ i ∈ insert (i3 D) (O D), (Srv D i).card ≤ (Gd D).card := by
  have hnF : ∀ i ∈ insert (i3 D) (O D), i ∉ F D := fun i hi hF => (mem_sdiff.mp hF).2 hi
  have hd : Set.PairwiseDisjoint (↑(insert (i3 D) (O D)) : Set (Fin 7)) (Srv D) := by
    intro i hi j hj hne
    change Disjoint _ _
    rw [disjoint_left]; intro v hv hv'
    have h1 := (mem_filter.mp hv).2.2.1
    rw [(mem_filter.mp hv').2.2.1] at h1
    have h2 : i ∈ insert j (F D) := by rw [h1]; exact mem_insert_self _ _
    exact hne ((mem_insert.mp h2).resolve_right (hnF i (mem_coe.mp hi)))
  rw [← card_biUnion hd]
  refine card_le_card_of_forall_subsingleton (fun v t => v ∈ Y D ∧ ∃ f ∈ F D, (({v, t} : Finset (Fin 12)), f) ∈ Circumstances.A D) ?_ ?_
  · intro v hv
    obtain ⟨i, _, hv⟩ := mem_biUnion.mp hv
    obtain ⟨_, hY, _, f, hf, t, hp⟩ := mem_filter.mp hv
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, f, hf, v, hY, hp⟩, hY, f, hf, hp⟩
  · rintro t _ a ⟨_, ha, f, hf, hp⟩ b ⟨_, _, g, hg, hq⟩
    exact (good_uniq D h hf hg ha hp hq).1.symm

/-- After a swap at a good point its six residual neighbours see every color which the point misses. -/
theorem key (D : Circumstances) (h : oneQuadThirteen D) {f : Fin 7} (hf : f ∈ F D) {y z : Fin 12} (hy : y ∈ Y D)
    (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) {i : Fin 7} (hiF : i ∉ F D)
    (hi : (({Circumstances.x D, z} : Finset (Fin 12)), i) ∉ Circumstances.A D) {u : Fin 12}
    (hu : u ∈ insert y (nb (remaining (Circumstances.M D) (Circumstances.A D)) z)) :
    u ≠ Circumstances.x D ∧ (u ∈ Cov D i ∨ (({u, Circumstances.x D} : Finset (Fin 12)), i) ∈ Circumstances.A D ∨
      ∃ v ∈ Srv D i, (({u, v} : Finset (Fin 12)), i) ∈ Circumstances.A D) := by
  obtain ⟨hzW, _, hz5, o, ho, hpo, huz⟩ := good D h hf hy hp
  have hA := Circumstances.valid D
  have he : ({Circumstances.x D, y} : Finset (Fin 12)) ∈ remaining (Circumstances.M D) (Circumstances.A D) := mem_nb.mp hy
  have hxy := mem_pair_ne (mem_sdiff.mp he).1
  have hyz := mem_pair_ne (hA.1 _ hp).1
  have hxz := mem_pair_ne (hA.1 _ hpo).1
  have hio : i ≠ o := fun e => hi (e ▸ hpo)
  have hif : i ≠ f := fun e => hiF (e ▸ hf)
  have hux : u ≠ Circumstances.x D := by
    rcases mem_insert.mp hu with e | hu
    · rw [e]; exact hxy.symm
    · rintro rfl
      refine (mem_sdiff.mp (mem_nb.mp hu)).2 (mem_image.mpr ⟨_, hpo, ?_⟩)
      exact Finset.pair_comm _ _
  refine ⟨hux, ?_⟩
  obtain ⟨hD, hphi, _, hDz, _, hDu, _, hDr⟩ := swap_tie_of_rdeg6_5 hA (Circumstances.residualSix D) hz5 he hp (F_not hf)
  obtain ⟨_, _, _, hrest⟩ := swap_rdeg hA hxy hxz hyz hp (F_not hf) he
  set E := insert (({Circumstances.x D, y} : Finset (Fin 12)), f) ((Circumstances.A D).erase (({y, z} : Finset (Fin 12)), f)) with hE
  have hmin : ∀ G, Valid (Circumstances.c D) G → phi (Circumstances.M D) E ≤ phi (Circumstances.M D) G := fun G hG =>
    hphi.symm ▸ Circumstances.minimal D G hG
  have hiz : i ∉ used (Circumstances.c D) E z := by
    rw [hDu, huz]; intro hh
    exact (mem_insert.mp (mem_erase.mp hh).2).elim hio hiF
  have hzu : ({z, u} : Finset (Fin 12)) ∈ remaining (Circumstances.M D) E := by
    rcases mem_insert.mp hu with e0 | hu
    · rw [e0, Finset.pair_comm]
      refine mem_sdiff.mpr ⟨(hA.1 _ hp).1, fun hh => ?_⟩
      rw [hE, image_insert] at hh
      rcases mem_insert.mp hh with e | hh
      · have e1 : ({y, z} : Finset (Fin 12)) = {Circumstances.x D, y} := e
        have : z ∈ ({Circumstances.x D, y} : Finset (Fin 12)) := by rw [← e1]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with e | e
        · exact hxz e.symm
        · exact hyz e.symm
      · exact fresh_erase hA hp hh
    · refine hDr _ (mem_nb.mp hu) ?_
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxz, hux.symm⟩
  rcases mem_union.mp ((suba2_edge_cov hD hmin hzu i).resolve_left hiz) with ht | hpq
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ht⟩)
  obtain ⟨q, hq, huq, hqi⟩ := mem_pc.mp hpq
  obtain ⟨v, hv⟩ := two_in (pair2 (hD.1 _ hq).1) huq
  have hqA : q ∈ Circumstances.A D := by
    rcases mem_insert.mp hq with e | hq
    · rw [e] at hqi; exact absurd hqi.symm hif
    · exact (mem_erase.mp hq).2
  have hqe : q = (({u, v} : Finset (Fin 12)), i) := Prod.ext hv.2 hqi
  rw [hqe] at hq hqA
  right
  by_cases hvx : v = Circumstances.x D
  · left; rw [← hvx]; exact hqA
  right
  obtain ⟨hzv, hge⟩ := swap_rdeg_ge hD hmin hzu hq hiz
  rw [hDz, hrest v hvx hzv.symm] at hge
  have h5 : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v := by omega
  have hvq : v ∈ ({u, v} : Finset (Fin 12)) := by simp
  have hiv : i ∈ used (Circumstances.c D) (Circumstances.A D) v := mem_union_right _ (mem_pc.mpr ⟨_, hqA, hvq, rfl⟩)
  have hac : 1 ≤ ac (Circumstances.A D) v := card_pos.mpr ⟨_, mem_filter.mpr ⟨hqA, hvq⟩⟩
  have hb := bound_D D v
  have hs := residual_split hA v
  by_cases hvY : v ∈ Y D
  · have hsub : insert i (F D) ⊆ used (Circumstances.c D) (Circumstances.A D) v := insert_subset hiv (full_Y D hvY)
    have hc4 : (insert i (F D)).card = 4 := by rw [card_insert_of_notMem hiF, F_card]
    obtain ⟨_, t2, _, t4⟩ := tight D h (Y_T D hvY) h5 (hc4 ▸ card_le_card hsub)
    have huv := (eq_of_subset_of_card_le hsub (by omega)).symm
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, hvY, huv, ?_⟩, hqA⟩
    obtain ⟨r, hr, hrne⟩ := exists_mem_ne (show 1 < (ai (Circumstances.A D) v).card by change 1 < ac (Circumstances.A D) v; omega)
      (({u, v} : Finset (Fin 12)), i)
    obtain ⟨hrA, hvr⟩ := mem_filter.mp hr
    have hru : r.2 ∈ used (Circumstances.c D) (Circumstances.A D) v := mem_union_right _ (mem_pc.mpr ⟨r, hrA, hvr, rfl⟩)
    rw [huv] at hru
    have hrF := (mem_insert.mp hru).resolve_left (fun e => hrne (same_pair D hrA hqA e hvr hvq))
    obtain ⟨t, ht⟩ := two_in (pair2 (hA.1 _ hrA).1) hvr
    exact ⟨r.2, hrF, t, by rw [← ht.2]; exact hrA⟩
  · exfalso
    rcases split_WY D hvx hvY with hW | hW
    · obtain ⟨_, _, hvT, o', ho', hpo'⟩ := W_D D hW
      have hio' : i ≠ o' := fun e => hux (same_far D hqA hpo' (same_pair D hqA hpo' e hvq (by simp))).1
      have hsub := insert_subset hiv (full_W D hvx hpo')
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨hio', hiF⟩), card_insert_of_notMem (O_F ho'), F_card,
        used_card (Circumstances.proper D) hA] at hc
      have := td2 D h hvT
      omega
    · have : ¬ td (Circumstances.M D) v ≤ 2 := fun hh => W34_D D h hW hh
      omega

theorem P_card (D : Circumstances) (h : oneQuadThirteen D) {f : Fin 7} (hf : f ∈ F D) {y z : Fin 12} (hy : y ∈ Y D)
    (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) :
    (insert y (nb (remaining (Circumstances.M D) (Circumstances.A D)) z)).card = 6 := by
  have h5 : PairDegree (remaining (Circumstances.M D) (Circumstances.A D)) z = 5 := (good D h hf hy hp).2.2.1
  rw [card_insert_of_notMem, nb_card (E := remaining (Circumstances.M D) (Circumstances.A D)) (fun e he => pair2 (mem_sdiff.mp he).1), h5]
  exact fun hh => (mem_sdiff.mp (mem_nb.mp hh)).2 (mem_image.mpr ⟨_, hp, Finset.pair_comm _ _⟩)

theorem O_bound (D : Circumstances) (h : oneQuadThirteen D) {i : Fin 7} (hi : i ∈ O D)
    (hz : ∃ z ∈ Gd D, (({Circumstances.x D, z} : Finset (Fin 12)), i) ∉ Circumstances.A D) :
    5 ≤ (Cov D i).card + (Srv D i).card := by
  obtain ⟨z, hzG, hzi⟩ := hz
  obtain ⟨_, f, hf, y, hy, hp⟩ := mem_filter.mp hzG
  have h6 := P_card D h hf hy hp
  set P := insert y (nb (remaining (Circumstances.M D) (Circumstances.A D)) z)
  have h1 : (P \ Cov D i).card ≤ (insert (Circumstances.x D) (Srv D i)).card := by
    refine card_partner D i _ _ fun u hu => ?_
    obtain ⟨hu, huC⟩ := mem_sdiff.mp hu
    rcases (key D h hf hy hp (O_F hi) hzi hu).2 with hc | hc | ⟨v, hv, hc⟩
    · exact absurd hc huC
    · exact ⟨_, mem_insert_self _ _, hc⟩
    · exact ⟨v, mem_insert_of_mem hv, hc⟩
  have h2 := card_insert_le (Circumstances.x D) (Srv D i)
  have h3 := card_le_card_sdiff_add_card (s := P) (t := Cov D i)
  omega

theorem i3_bound (D : Circumstances) (h : oneQuadThirteen D) (hz : (Gd D).Nonempty) : 7 ≤ (Cov D (i3 D)).card + (Srv D (i3 D)).card := by
  obtain ⟨z, hzG⟩ := hz
  obtain ⟨_, f, hf, y, hy, hp⟩ := mem_filter.mp hzG
  have h6 := P_card D h hf hy hp
  have hxT : Circumstances.x D ∈ (SubA2Frame.Tx (Circumstances.labels D)).1 := (Tx_D D).2.2.1
  have hno : ∀ q ∈ Circumstances.A D, Circumstances.x D ∈ q.1 → q.2 ≠ i3 D := fun q hq hxq e =>
    disjoint_left.mp (((Circumstances.valid D).1 q hq).2 _ ((SubA2Frame.hTxc (Circumstances.labels D)).trans e.symm)) hxT hxq
  have hkey := fun (u : Fin 12) (hu : u ∈ insert y (nb (remaining (Circumstances.M D) (Circumstances.A D)) z)) =>
    key D h hf hy hp (i3_F D) (fun hh => hno _ hh (by simp) rfl) hu
  set P := insert y (nb (remaining (Circumstances.M D) (Circumstances.A D)) z)
  have h1 : (P \ Cov D (i3 D)).card ≤ (Srv D (i3 D)).card := by
    refine card_partner D (i3 D) _ _ fun u hu => ?_
    obtain ⟨hu, huC⟩ := mem_sdiff.mp hu
    rcases (hkey u hu).2 with hc | hc | hc
    · exact absurd hc huC
    · exact absurd rfl (hno _ hc (by simp))
    · exact hc
  have h2 : insert (Circumstances.x D) P ⊆ Cov D (i3 D) ∪ (P \ Cov D (i3 D)) := by
    intro u hu
    by_cases hc : u ∈ Cov D (i3 D)
    · exact mem_union_left _ hc
    · rcases mem_insert.mp hu with rfl | hu
      · exact absurd (mem_Cov (mem_tc.mpr ⟨_, hxT, SubA2Frame.hTxc (Circumstances.labels D)⟩)) hc
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, hc⟩)
  have h3 := card_le_card h2
  rw [card_insert_of_notMem (fun hh => (hkey _ hh).1 rfl), h6] at h3
  have h4 := card_union_le (Cov D (i3 D)) (P \ Cov D (i3 D))
  omega

theorem countF {c1 c2 c3 r1 r2 r3 a1 a2 a3 g : ℕ} (hr : r1 + r2 + r3 ≤ 1) (g1 : 1 ≤ g) (g3 : g ≤ 3) (ha : a1 + a2 + a3 ≤ g)
    (f1 : 6 + g ≤ 3 * c1 + r1 + 2 * a1) (f2 : 6 + g ≤ 3 * c2 + r2 + 2 * a2) (f3 : 6 + g ≤ 3 * c3 + r3 + 2 * a3) :
    7 ≤ c1 + c2 + c3 := by
  have h1 : a1 ≤ 3 := by omega
  have h2 : a2 ≤ 3 := by omega
  have h3 : a3 ≤ 3 := by omega
  interval_cases g <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> omega

/-- The final count. The numbers `b`, `q`, `a`, `s` count blocks, quads, free pairs and servers of a color. -/
theorem count {b0 b1 b2 b3 c1 c2 c3 q0 q1 q2 q3 r1 r2 r3 a1 a2 a3 s0 s1 s2 s3 g : ℕ}
    (hb : b0 + (b1 + b2 + b3) + (c1 + c2 + c3) = 13) (hq : q0 + (q1 + q2 + q3) + (r1 + r2 + r3) = 1) (h0 : b0 = 2)
    (p1 : 1 ≤ b1) (p2 : 1 ≤ b2) (p3 : 1 ≤ b3) (g1 : 1 ≤ g) (g3 : g ≤ 3) (ha : a1 + a2 + a3 ≤ g) (hs : s0 + (s1 + s2 + s3) ≤ g)
    (f1 : 6 + g ≤ 3 * c1 + r1 + 2 * a1) (f2 : 6 + g ≤ 3 * c2 + r2 + 2 * a2) (f3 : 6 + g ≤ 3 * c3 + r3 + 2 * a3)
    (e0 : 7 ≤ 3 * b0 + q0 + s0)
    (e : (5 ≤ 3 * b1 + q1 + s1 ∧ 5 ≤ 3 * b2 + q2 + s2 ∧ 5 ≤ 3 * b3 + q3 + s3) ∨ (g = 1 ∧
      ((5 ≤ 3 * b1 + q1 + s1 ∧ 5 ≤ 3 * b2 + q2 + s2) ∨ (5 ≤ 3 * b1 + q1 + s1 ∧ 5 ≤ 3 * b3 + q3 + s3) ∨
        (5 ≤ 3 * b2 + q2 + s2 ∧ 5 ≤ 3 * b3 + q3 + s3)))) : False := by
  have hc : 7 ≤ c1 + c2 + c3 := countF (by omega) g1 g3 ha f1 f2 f3
  have hb' : b1 + b2 + b3 ≤ 4 := by omega
  clear f1 f2 f3 hb ha
  have x1 : b1 = 1 ∨ 2 ≤ b1 := by omega
  have x2 : b2 = 1 ∨ 2 ≤ b2 := by omega
  have x3 : b3 = 1 ∨ 2 ≤ b3 := by omega
  rcases e with ⟨e1, e2, e3⟩ | ⟨rfl, ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> rcases x1 with rfl | x1 <;> rcases x2 with rfl | x2 <;>
    rcases x3 with rfl | x3 <;> omega

theorem leaf1 (D : Circumstances) (h : oneQuadThirteen D) (hc : colorSize D = 2) {f : Fin 7} (hf : f ∈ F D)
    {y z : Fin 12} (hy : y ∈ Y D) (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) : False := by
  have hzG : z ∈ Gd D := mem_filter.mpr ⟨mem_univ _, f, hf, y, hy, hp⟩
  obtain ⟨f1, f2, f3, n12, n13, n23, hF⟩ := card_eq_three.mp (F_card D)
  have hsF : ∀ g : Fin 7 → ℕ, ∑ i ∈ F D, g i = g f1 + g f2 + g f3 := fun g => by
    rw [hF, sum_insert (by simp [n12, n13]), sum_pair n23, add_assoc]
  have m1 : f1 ∈ F D := by rw [hF]; simp
  have m2 : f2 ∈ F D := by rw [hF]; simp
  have m3 : f3 ∈ F D := by rw [hF]; simp
  have k0 : i0 D ∈ O D := by simp [O]
  have k1 : i1 D ∈ O D := by simp [O]
  have k2 : i2 D ∈ O D := by simp [O]
  have hb := sum_csz D h
  have hq := sum_qd D h
  have ha := sum_Af D h
  have hs := sum_Srv D h
  rw [sum_split D, hsF] at hb hq
  rw [hsF (fun i => (Af D i).card)] at ha
  rw [sum_insert (i3_O D), show O D = {i0 D, i1 D, i2 D} from rfl,
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨SubA2Frame.hi01 (Circumstances.labels D), SubA2Frame.hi02 (Circumstances.labels D)⟩),
    sum_pair (SubA2Frame.hi12 (Circumstances.labels D)), ← add_assoc (Srv D (i0 D)).card] at hs
  have hg3 : (Gd D).card ≤ 3 := by
    refine (card_le_card (fun v hv => ?_)).trans (card_le_three (a := w0 D) (b := w1 D) (c := w2 D))
    obtain ⟨_, g, hg, t, ht, hq⟩ := mem_filter.mp hv
    exact (good D h hg ht hq).1
  have hOb : ∀ i ∈ O D, 5 ≤ 3 * csz (Circumstances.c D) i + qd D i + (Srv D i).card ∨
      ((Gd D).card = 1 ∧ (({Circumstances.x D, z} : Finset (Fin 12)), i) ∈ Circumstances.A D) := fun i hi => by
    by_cases hh : ∃ z ∈ Gd D, (({Circumstances.x D, z} : Finset (Fin 12)), i) ∉ Circumstances.A D
    · left; have := O_bound D h hi hh; have := Cov_le D h i; omega
    · right
      push Not at hh
      refine ⟨le_antisymm (card_le_one.mpr fun a ha b hb => ?_) (card_pos.mpr ⟨z, hzG⟩), hh z hzG⟩
      have qa := hh a ha; have qb := hh b hb
      rw [Finset.pair_comm] at qa qb
      exact (same_far D qa qb (same_pair D qa qb rfl (v := Circumstances.x D) (by simp) (by simp))).1
  have hun : ∀ i j, (({Circumstances.x D, z} : Finset (Fin 12)), i) ∈ Circumstances.A D →
      (({Circumstances.x D, z} : Finset (Fin 12)), j) ∈ Circumstances.A D → i = j := fun i j hi hj => by
    by_contra hne
    exact ((Circumstances.valid D).2 _ hi _ hj (fun e => hne (Prod.mk.inj e).2)).1 rfl
  have b1 := F_bound D h m1; have b1' := Cov_le D h f1
  have b2 := F_bound D h m2; have b2' := Cov_le D h f2
  have b3 := F_bound D h m3; have b3' := Cov_le D h f3
  have b0 := i3_bound D h ⟨z, hzG⟩; have b0' := Cov_le D h (i3 D)
  refine count hb hq hc (Circumstances.nonemptyColors D _) (Circumstances.nonemptyColors D _) (Circumstances.nonemptyColors D _)
    (card_pos.mpr ⟨z, hzG⟩) hg3 ha hs (by omega) (by omega) (by omega) (by omega) ?_
  rcases hOb _ k0 with e0 | ⟨g0, e0⟩
  · rcases hOb _ k1 with e1 | ⟨g1, e1⟩
    · rcases hOb _ k2 with e2 | ⟨g2, e2⟩
      · exact Or.inl ⟨e0, e1, e2⟩
      · exact Or.inr ⟨g2, Or.inl ⟨e0, e1⟩⟩
    · rcases hOb _ k2 with e2 | ⟨g2, e2⟩
      · exact Or.inr ⟨g1, Or.inr (Or.inl ⟨e0, e2⟩)⟩
      · exact absurd (hun _ _ e1 e2) (SubA2Frame.hi12 (Circumstances.labels D))
  · rcases hOb _ k1 with e1 | ⟨g1, e1⟩
    · rcases hOb _ k2 with e2 | ⟨g2, e2⟩
      · exact Or.inr ⟨g0, Or.inr (Or.inr ⟨e1, e2⟩)⟩
      · exact absurd (hun _ _ e0 e2) (SubA2Frame.hi02 (Circumstances.labels D))
    · exact absurd (hun _ _ e0 e1) (SubA2Frame.hi01 (Circumstances.labels D))

end C00Large1
end

open Finset
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro D hc h _ _ ⟨f, hf, y, hy, z, _, hp⟩
  exact C00Large1.leaf1 D h hc hf hy hp
