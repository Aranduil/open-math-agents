import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! With no outer use of the fixed color a free pair cannot leave the residual set. The thirteen large blocks have no proper six-coloring.
A search over partial linear systems on twelve points, which is written with
machine words and evaluated by the kernel, shows that some points then lie on
enough large blocks. The search is proved sound below. A stored state lists the
blocks seen so far and the points whose blocks are all known. The rest is
degree counting in the core. -/

section
namespace C00Large3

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
end C00Large3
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

namespace C00Large3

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

theorem leaf3 (D : Circumstances) (h : oneQuadThirteen D) (hw : wCount D = 0) (hy3 : yCount D = 3) {f : Fin 7} (hf : f ∈ F D)
    {y z : Fin 12} (hy : y ∈ Y D) (hz : z ∉ Y D) (hp : (({y, z} : Finset (Fin 12)), f) ∈ Circumstances.A D) : False := by
  rcases split_WY D (fpair_D D hf hy hp).2.1 hz with hW | hW
  · have h0 := see0 D (by omega) hf hy hz hp
    have h1 : 0 < wCount D := card_pos.mpr ⟨z, mem_filter.mpr ⟨hW, h0⟩⟩
    omega
  · exact no34 D h hf hy hW hp

end C00Large3
end

open Finset
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro D _ h _ hw hy3 _ ⟨f, hf, y, hy, z, hz, hp⟩
  exact C00Large3.leaf3 D h hw hy3 hf hy hz hp
