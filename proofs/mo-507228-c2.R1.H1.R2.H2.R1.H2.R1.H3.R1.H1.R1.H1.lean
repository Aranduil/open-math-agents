import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from the length-14 support and interval certificates in
-- sun-consecutive-lcm at commit 5cb1ddc. Long runs of zeros or ones
-- in a bit mask are represented exactly by shifting and adding or
-- subtracting the remaining low bits.
namespace SunCheck14
def addDigits (a n b : Nat) := (a <<< n) + b
def subDigits (a n b : Nat) := (a <<< n) - b
end SunCheck14

-- SunRaster
section
namespace SunRaster

abbrev Site := Nat × List Nat

def roll (scale bits prev : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if prev ≤ x then (bits ||| roll scale bits x xs) <<< ((x-prev)*scale)
    else 0


inductive Plan where
  | one
  | add (d : Nat) (a : Plan)
  | dup (d : Nat) (a : Plan)
  | both (a b : Plan)

def Plan.vals : Plan → List Nat
  | .one => [0]
  | .add d a => a.vals.map (· + d)
  | .dup d a => a.vals ++ a.vals.map (· + d)
  | .both a b => a.vals ++ b.vals

def Plan.calc (s v : Nat) : Plan → Nat
  | .one => v
  | .add d a => a.calc s v <<< (d*s)
  | .dup d a => let r := a.calc s v; r ||| (r <<< (d*s))
  | .both a b => a.calc s v ||| b.calc s v

abbrev Node := Nat × Plan
def expand (u : Node) : Site := (u.1, u.2.vals)
def pack (clip pitch : Nat) : List Node → Nat
  | [] => 1
  | u :: us =>
    let tail := pack clip pitch us
    clip &&& u.2.calc (pitch+u.1) tail


def raiseSite (d : Nat) (u : Site) : Site := (u.1+d,u.2)
def collect (pitch t j d bits : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let part := (bits >>> (pitch*(t-x))) &&& ((1 <<< pitch) - 1)
    (part <<< (x*j+d*(t-x))) ||| collect pitch t j d bits xs

structure Grid where
  width : Nat
  t : Nat
  offset : Nat
  pivot : Site
  rest : List Node
  out : Nat

def Grid.sites (g : Grid) : List Site := g.pivot :: (g.rest.map expand).map (raiseSite g.offset)

def Grid.pitch (g : Grid) := g.width * g.t + 1

def Grid.ok (g : Grid) : Bool :=
  let clip := (1 <<< (g.pitch*(g.t+1))) - 1
  let bits := pack clip g.pitch g.rest
  g.rest.all (fun u => decide (u.1 ≤ g.width)) &&
  g.pivot.2.all (fun x => decide (x ≤ g.t)) &&
  g.out &&& collect g.pitch g.t g.pivot.1 g.offset bits g.pivot.2 == g.out

end SunRaster
end

-- SunRows
section
open Finset

namespace SunRows

def Cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Guard {k : ℕ} (P R : ℕ) (d : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
    Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
    p ^ (Cap i).factorization p ∣ d i

def Hit (k T z : ℕ) : Prop :=
  ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
    (∀ i, 0 < a i ∧ a i ∣ Cap i) ∧ Guard P R a ∧
    (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
    z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

def Cover (k : ℕ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T → Hit k T z

end SunRows

namespace SunSupports

def HasMoment {k : ℕ} (d : Fin k → ℕ) (S Z : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ d i ∣ a i ∧ a i ∣ SunRows.Cap i) ∧
    (∑ i, a i) = S ∧ (∑ i, a i * i.val) = Z

def Span {k : ℕ} (d : Fin k → ℕ) (S lo hi : ℕ) : Prop :=
  ∀ Z, lo ≤ Z → Z < hi → HasMoment d S Z

end SunSupports

namespace SunRows
open SunSupports

def Conditions {k : ℕ} (T P R S : ℕ) (d : Fin k → ℕ) : Prop :=
  0 < P ∧ R < P ∧ Guard P R d ∧ S ≤ (k-1).factorial ∧ S * P ∣ T

theorem hit {k T P R S Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : HasMoment d S Z)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z := by
  obtain ⟨hp,hr,g,small,period⟩ := c
  obtain ⟨a,ha,mass,moment⟩ := support
  refine ⟨P,R,a,hp,hr,fun i => ⟨(ha i).1,(ha i).2.2⟩,?_,?_,?_,?_⟩
  · exact fun p prime lt i e => (g p prime lt i e).trans (ha i).2.1
  · exact mass.le.trans small
  · rwa [mass]
  · rwa [mass, moment]

theorem span_hit {k T P R S lo hi Z z : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (support : Span d S lo hi)
    (l : lo ≤ Z) (h : Z < hi)
    (eq : z ≡ S * R + Z [MOD S * P]) : Hit k T z :=
  hit c (support Z l h) eq

end SunRows
end

-- SunRasterSound
section
namespace SunRaster

inductive Choice : List Site → ℕ → ℕ → Prop where
  | nil : Choice [] 0 0
  | cons {u : Site} {x t y : ℕ} {us} :
    x ∈ u.2 → Choice us t y → Choice (u :: us) (x+t) (u.1*x+y)

theorem inside {a b i : ℕ} (sub : a &&& b = a)
    (hit : a.testBit i = true) : b.testBit i = true := by
  have e := congrArg (fun n : ℕ => n.testBit i) sub
  simpa only [Nat.testBit_and, hit, Bool.true_and] using e

theorem rolling {scale bits prev n : ℕ} {xs : List ℕ}
    (hit : (roll scale bits prev xs).testBit n = true) :
    ∃ x ∈ xs, ∃ c, n + prev*scale = c + x*scale ∧ bits.testBit c = true := by
  induction xs generalizing prev n with
  | nil => simp [roll] at hit
  | cons x xs ih =>
    by_cases h : prev ≤ x
    · simp only [roll, if_pos h, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true] at hit
      have e : (x-prev)*scale + prev*scale = x*scale := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h]
      rcases hit with ⟨_,one|more⟩
      · exact ⟨x, List.mem_cons_self, _, by omega, one⟩
      · obtain ⟨w,hw,c,hc,hb⟩ := ih more
        exact ⟨w,List.mem_cons_of_mem x hw,c,by omega,hb⟩
    · simp [roll,h] at hit


theorem planSound {s v n : Nat} {a : Plan}
    (h : (a.calc s v).testBit n = true) :
    ∃ x ∈ a.vals, ∃ c, n = c + x*s ∧ v.testBit c = true := by
  induction a generalizing n with
  | one => exact ⟨0, by simp [Plan.vals], n, by simp, h⟩
  | add d a ih =>
    simp only [Plan.calc, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x,hx,c,e,b⟩ := ih h.2
    exact ⟨x+d,List.mem_map.mpr ⟨x,hx,rfl⟩,c,by rw [Nat.add_mul]; omega,b⟩
  | dup d a ih =>
    simp only [Plan.calc, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h|h
    · obtain ⟨x,hx,p⟩ := ih h
      exact ⟨x,List.mem_append_left _ hx,p⟩
    · obtain ⟨x,hx,c,e,b⟩ := ih h.2
      exact ⟨x+d,List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩),c,
        by rw [Nat.add_mul]; omega,b⟩
  | both a b ia ib =>
    simp only [Plan.calc, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨x,hx,p⟩ := ia h
      exact ⟨x,List.mem_append_left _ hx,p⟩
    · obtain ⟨x,hx,p⟩ := ib h
      exact ⟨x,List.mem_append_right _ hx,p⟩

theorem packed {clip pitch w code : ℕ} {l : List Node}
    (hw : ∀ u ∈ l, u.1 ≤ w)
    (h : (pack clip pitch l).testBit code = true) :
    ∃ a b : ℕ, code = pitch*a + b ∧ b ≤ w*a ∧ Choice (l.map expand) a b := by
  induction l generalizing code with
  | nil =>
    simp only [pack, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,0, by simp [h], Nat.zero_le _, Choice.nil⟩
  | cons u us ih =>
    simp only [pack, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨x,hx,c,e,hc⟩ := planSound h.2
    obtain ⟨t,y,ec,lim,proof⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem u hv)) hc
    have l := Nat.mul_le_mul_right x (hw u (List.mem_cons_self ..))
    refine ⟨x+t, u.1*x+y, ?_, ?_, Choice.cons (u:=expand u) hx proof⟩
    · rw [ec, Nat.mul_comm x, Nat.add_mul] at e
      rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]; omega


theorem raiseChoice (d : Nat) {a b : Nat} {l : List Site} (c : Choice l a b) :
    Choice (l.map (raiseSite d)) a (b+d*a) := by
  induction c with
  | nil => simpa using Choice.nil
  | @cons u x t y us hx _ ih =>
    have e : u.1*x+y+d*(x+t) = (u.1+d)*x+(y+d*t) := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    rw [e]
    exact Choice.cons (u:=raiseSite d u) hx ih

theorem collected {p t j d y bits : ℕ} {xs : List ℕ}
    (h : (collect p t j d bits xs).testBit y = true) :
    ∃ x ∈ xs, ∃ z < p, y = j*x + (z+d*(t-x)) ∧ bits.testBit (p*(t-x)+z) = true := by
  induction xs with
  | nil => simp [collect] at h
  | cons x xs ih =>
    simp only [collect, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight] at h
    rcases h with ⟨le,bit,mask⟩ | rest
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at mask
      refine ⟨x, List.mem_cons_self, _, mask, by rw [Nat.mul_comm j]; omega, ?_⟩
      simpa only [Nat.add_comm] using bit
    · obtain ⟨x,hx,ok⟩ := ih rest
      exact ⟨x,List.mem_cons_of_mem _ hx,ok⟩

theorem slice {a b w t s z : ℕ}
    (small : s ≤ t) (bound : b ≤ w*a) (hz : z < w*t+1)
    (h : (w*t+1)*s + z = (w*t+1)*a + b) : s = a ∧ z = b := by
  rcases lt_trichotomy a s with lt|eq|gt
  · have m := Nat.mul_le_mul_left (w*t+1) (show a+1 ≤ s from lt)
    have n := Nat.mul_le_mul_left w (show a ≤ t by omega)
    rw [Nat.mul_succ] at m
    omega
  · subst a; exact ⟨rfl, Nat.add_left_cancel h⟩
  · have m := Nat.mul_le_mul_left (w*t+1) (show s+1 ≤ a from gt)
    rw [Nat.mul_succ] at m
    omega

theorem Grid.sound {g : Grid} (ok : g.ok = true) {y : ℕ}
    (h : g.out.testBit y = true) : Choice g.sites g.t y := by
  simp only [Grid.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨x,hx,z,hz,e,hb⟩ := collected (inside ok.2 h)
  have hw : ∀ u ∈ g.rest, u.1 ≤ g.width :=
    ok.1.1
  obtain ⟨a,b,eq,lim,c⟩ := packed hw hb
  obtain ⟨rfl,rfl⟩ := slice (Nat.sub_le g.t x) lim hz eq
  rw [e]
  have step := Choice.cons (u:=g.pivot) hx (raiseChoice g.offset c)
  rwa [Nat.add_sub_of_le (ok.1.2 x hx)] at step

end SunRaster
end

-- SunPanels
section
namespace SunRaster
abbrev Panel := ℕ × List ℕ

def masks : List Panel → ℕ
  | [] => 0
  | p :: ps => p.1 ||| masks ps

def stretch (d L : ℕ) (sel : List ℕ) : ℕ :=
  if d = 1 then L else roll d 1 0 sel

def check (q low high goal : ℕ) (ps : List Panel) : Bool :=
  let want := (1 <<< q) - 1
  (want &&& masks ps == want) &&
    ps.all (fun p =>
       (goal &&& roll 1 high 0 p.2 == goal) &&
       p.2.all (fun j => p.1 &&& (low >>> (q*j)) == p.1))

theorem stretch_bit {d L i : ℕ} {sel : List ℕ}
    (valid : ∀ x ∈ sel, L.testBit x = true)
    (h : (stretch d L sel).testBit i = true) :
    ∃ x, L.testBit x = true ∧ i = d*x := by
  by_cases e : d = 1
  · exact ⟨i,by simpa [stretch,e] using h,by simp [e]⟩
  rw [stretch,if_neg e] at h
  obtain ⟨x,hx,c,eq,hc⟩ := rolling h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hc
  exact ⟨x,valid x hx,by simpa [hc,Nat.mul_comm] using eq⟩

theorem mask_hit {r : ℕ} {ps : List Panel} (h : (masks ps).testBit r = true) :
    ∃ p ∈ ps, p.1.testBit r = true := by
  induction ps with
  | nil => simp [masks] at h
  | cons p ps ih =>
    simp only [masks, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a|b
    · exact ⟨p,List.mem_cons_self,a⟩
    · obtain ⟨v,hv,bit⟩ := ih b
      exact ⟨v,List.mem_cons_of_mem p hv,bit⟩

theorem panel_hit {q X Y goal r b : ℕ} {ps : List Panel}
    (ok : check q X Y goal ps = true)
    (hr : r < q) (hb : goal.testBit b = true) :
    ∃ x y, X.testBit x = true ∧ Y.testBit y = true ∧ q*b+r = x + q*y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have bit : ((1 <<< q)-1 : ℕ).testBit r = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hr
  obtain ⟨p,hp,hm⟩ := mask_hit (inside ok.1 bit)
  obtain ⟨a,c⟩ := ok.2 p hp
  obtain ⟨j,hj,y,e,hit⟩ := rolling (inside a hb)
  have hi := inside (c j hj) hm
  rw [Nat.testBit_shiftRight] at hi
  simp only [Nat.mul_one, Nat.add_zero] at e
  exact ⟨_,y,hi,hit,by rw [e,Nat.mul_add];omega⟩

structure Panels where
  d : ℕ
  q : ℕ
  off : ℕ
  sel : List ℕ
  goal : ℕ
  rows : List Panel

def Panels.ok (p : Panels) (L H : ℕ) : Bool :=
  decide (0 < p.q) &&
  p.sel.all (fun x => L.testBit x) &&
  check p.q (stretch p.d L p.sel <<< p.off) H p.goal p.rows

theorem Panels.apply {p : Panels} {L H r b : ℕ}
    (ok : p.ok L H = true)
    (hr : r < p.q) (hb : p.goal.testBit b = true) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      p.q*b + r = p.off + p.d*x + p.q*y := by
  simp only [Panels.ok, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨a,y,hh,hy,e⟩ := panel_hit ok.2 hr hb
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨x,hx,eq⟩ := stretch_bit ok.1.2 hh.2
  exact ⟨x,y,hx,hy,by omega⟩

end SunRaster
end

-- SunRasterStep
section
namespace SunRaster
open Finset SunRows SunSupports

def Legal {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) : Prop :=
  0 < x ∧ need i ∣ x ∧ x ∣ Cap i

instance {k : ℕ} (need : Fin k → ℕ) (i : Fin k) (x : ℕ) :
    Decidable (Legal need i x) := by unfold Legal; infer_instance

def ids (l : ℕ) (us : List Site) : List ℕ := us.map fun u => l + u.1

def menu {k : ℕ} (need a : Fin k → ℕ) (l d : ℕ) (u : Site) : Bool :=
  if h : l+u.1 < k then
    let i : Fin k := ⟨l+u.1,h⟩
    u.2.all fun x => decide (Legal need i (a i+d*x))
  else false

variable {k : ℕ} {need a : Fin k → ℕ} {l d t y : ℕ} {us : List Site}

theorem use_choice (c : Choice us t y)
    (goods : us.all (menu need a l d) = true)
    (nd : (ids l us).Nodup)
    (base : ∀ i, Legal need i (a i)) :
    ∃ f : Fin k → ℕ, (∀ i, Legal need i (f i)) ∧
      (∀ i : Fin k, i.val ∉ ids l us → f i = a i) ∧
      (∑ i, f i) = (∑ i, a i) + d*t ∧
      (∑ i, f i * i.val) = (∑ i, a i * i.val) + d*(l*t + y) := by
  induction c with
  | nil => exact ⟨a,base,fun _ _ => rfl,by simp,by simp⟩
  | @cons u x t y us hx _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at goods
    rw [show ids l (u::us) = (l+u.1) :: ids l us by rfl, List.nodup_cons] at nd
    obtain ⟨f,hf,off,w,z⟩ := ih goods.2 nd.2
    have idx : l+u.1 < k := by
      by_contra h
      have bad := goods.1
      simp [menu,h] at bad
    let p : Fin k := ⟨l+u.1,idx⟩
    have eq : f p = a p := off p nd.1
    let g := fun j : Fin k => f j + if j = p then d*x else 0
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = p
      · subst j
        have valid := goods.1
        simp only [menu, dif_pos idx, List.all_eq_true, decide_eq_true_eq] at valid
        simpa only [g, if_true, eq] using valid _ hx
      · simpa only [g, if_neg h, Nat.add_zero] using hf j
    · intro j hj
      have n : j.val ≠ l+u.1 ∧ j.val ∉ ids l us := by simpa only [ids,List.map_cons,List.mem_cons,not_or] using hj
      have e : j ≠ p := fun h => n.1 (congrArg Fin.val h)
      simp [g,e,off j n.2]
    · simp only [g, sum_add_distrib, w, Finset.sum_ite_eq', mem_univ, if_true]
      ring
    · simp only [g, Nat.add_mul, sum_add_distrib, z, ite_mul, Nat.zero_mul,
        sum_ite_eq', mem_univ, if_true, p]
      ring

theorem agree {b : Fin k → ℕ} (g : us.all (menu need a l d) = true)
    (eq : ∀ i : Fin k, i.val ∈ ids l us → b i = a i) :
    us.all (menu need b l d) = true := by
  rw [List.all_eq_true] at g ⊢
  intro u hu
  have h := g u hu
  by_cases e : l + u.1 < k
  · have he := eq ⟨l+u.1,e⟩ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simpa only [menu, dif_pos e, he] using h
  · simp [menu, e] at h

theorem two {b q r z : ℕ} {L H : Grid}
    (left : L.ok = true) (right : H.ok = true)
    (base : ∀ i, Legal need i (a i))
    (ls : L.sites.all (menu need a l d) = true)
    (hs : H.sites.all (menu need a r q) = true)
    (nd : (ids l L.sites ++ ids r H.sites).Nodup)
    (x : L.out.testBit b = true) (y : H.out.testBit z = true) :
    HasMoment need ((∑ i, a i) + d*L.t + q*H.t)
      ((∑ i, a i * i.val) + d*(l*L.t + b) + q*(r*H.t + z)) := by
  rw [List.nodup_append] at nd
  obtain ⟨f,ok,off,w,u⟩ := use_choice (Grid.sound left x) ls nd.1 base
  have ready := agree (b:=f) hs (fun i hi => off i (fun e => nd.2.2 i.val e i.val hi rfl))
  obtain ⟨g,h,_,w',u'⟩ := use_choice (Grid.sound right y) ready nd.2.1 ok
  exact ⟨g,h,by rw [w',w],by rw [u',u]⟩

end SunRaster
end

-- SunReflect
section
namespace SunRows
open Finset

private theorem rev_cap {k : ℕ} (i : Fin k) : Cap i.rev = Cap i := by
  unfold Cap
  have u : k-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
  have v : i.rev.val = k-1-i.val := by rw [Fin.val_rev]; omega
  rw [u,v,mul_comm]

theorem rev_guard {k P R Q : ℕ} {a : Fin k → ℕ} (g : Guard P R a)
    (q : P ∣ R + Q + (k-1)) : Guard P Q (fun i => a i.rev) := by
  intro p hp pk i h
  rw [← rev_cap i]
  apply g p hp pk
  have s := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans q) h
  rwa [show R+Q+(k-1) - (Q+i.val) = R+i.rev.val by rw [Fin.val_rev]; omega] at s

theorem rev_moment {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, a i * i.val) + (∑ i : Fin k, a i.rev * i.val) = (∑ i, a i) * (k-1) := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin k => a i.rev * i.val)
  change ∑ i : Fin k, a i.rev.rev * i.rev.val = ∑ i : Fin k, a i.rev * i.val at h
  simp only [Fin.rev_rev] at h
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  congr 1
  rw [Fin.val_rev]
  omega

theorem reflect {k T z w : ℕ} (h : Hit k T z) (e : T ∣ z+w) : Hit k T w := by
  obtain ⟨P,R,a,hp,_,ha,g,small,per,hz⟩ := h
  let Q := (P - (R + (k-1)) % P) % P
  have q : P ∣ R+Q+(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    let u := R+(k-1)
    have s := Nat.mod_lt u hp
    rw [show R+Q+(k-1) = u + ((P-u%P)%P) by dsimp [Q,u]; omega]
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le s.le,Nat.mod_self]
  have mass : (∑ i : Fin k, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  refine ⟨P,Q,(fun i => a i.rev),hp,Nat.mod_lt _ hp,?_,rev_guard g q,?_,?_,?_⟩
  · intro i
    simpa only [rev_cap] using ha i.rev
  · rwa [mass]
  · rwa [mass]
  rw [mass]
  apply Nat.ModEq.add_left_cancel hz
  apply (Nat.modEq_zero_iff_dvd.mpr (per.trans e)).trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  have idn :
      (∑ i, a i) * R + (∑ i, a i * i.val) +
        ((∑ i, a i) * Q + (∑ i : Fin k, a i.rev * i.val)) =
        (∑ i, a i) * (R+Q+(k-1)) := by
    rw [Nat.mul_add, Nat.mul_add, ← rev_moment a]
    omega
  rw [idn]
  exact Nat.mul_dvd_mul_left _ q

end SunRows
end

-- SunIntervals
section
open SunSupports
namespace SunRows

/-- A whole congruence class is good at the final common period T. -/
def Good (k T m x : ℕ) : Prop := ∀ z, z ≡ x [MOD m] → Hit k T z

/-- A chosen representative of an interval need not be reduced modulo m. -/
def Run (k T m a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → Good k T m x

theorem run_of_span {k T P R S lo hi : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (s : Span d S lo hi) :
    Run k T (S*P) (S*R+lo) (S*R+hi) := by
  intro x l h z eq
  apply span_hit (Z := x-S*R) c s (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show S*R ≤ x by omega)]

theorem Good.reflect {k T m x y : ℕ} (h : Good k T m x)
    (pos : 0 < T) (d : m ∣ T) (e : m ∣ x+y) : Good k T m y := by
  intro z hz
  let w := T - z%T
  have sum : T ∣ w+z := by
    have q : T ∣ w+z%T := by
      dsimp [w]
      rw [Nat.sub_add_cancel (Nat.mod_lt z pos).le]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod_mod]
    exact Nat.mod_eq_zero_of_dvd q
  have e' : w+z ≡ x+y [MOD m] := (Nat.modEq_zero_iff_dvd.mpr
    (d.trans sum)).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
  exact SunRows.reflect (h w (Nat.ModEq.add_right_cancel hz e')) sum

end SunRows
end
-- SunBands14
section
namespace SunBands

def Band (k T P R S : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ b ∈ xs, SunRows.Run k T (S*P) (S*R+b.1) (S*R+b.2)

def needed14_1 : List (ℕ × ℕ) := [(3736471,10382551)]

def Needed14_1 : Prop := Band 14 5443200000 840 361 1080000 needed14_1

def needed14_2 : List (ℕ × ℕ) := [(1914549,12135669)]

def Needed14_2 : Prop := Band 14 5443200000 840 121 1080000 needed14_2

def needed14_3 : List (ℕ × ℕ) := [(1904470,12125590)]

def Needed14_3 : Prop := Band 14 5443200000 840 226 1080000 needed14_3

def needed14_4 : List (ℕ × ℕ) := [(2039976,12079016)]

def Needed14_4 : Prop := Band 14 5443200000 840 106 1080000 needed14_4

def needed14_5 : List (ℕ × ℕ) := [(3365681,10857101), (3175061,3230681), (3269561,3313841), (3326261,3365141), (3242561,3268481)]

def Needed14_5 : Prop := Band 14 5443200000 840 25 1080000 needed14_5

def needed14_6 : List (ℕ × ℕ) := [(3458562,10822542)]

def Needed14_6 : Prop := Band 14 5443200000 840 130 1080000 needed14_6

def needed14_7 : List (ℕ × ℕ) := [(2419053,9933153)]

def Needed14_7 : Prop := Band 14 5443200000 840 265 1080000 needed14_7

def needed14_8 : List (ℕ × ℕ) := [(2195494,9886174)]

def Needed14_8 : Prop := Band 14 5443200000 840 370 1080000 needed14_8

def needed14_9 : List (ℕ × ℕ) := [(2983161,10397901)]

def Needed14_9 : Prop := Band 14 5443200000 840 322 1080000 needed14_9

def needed14_10 : List (ℕ × ℕ) := [(1947819,12118539)]

def Needed14_10 : Prop := Band 14 5443200000 840 241 1080000 needed14_10

def needed14_11 : List (ℕ × ℕ) := [(1968652,12142732)]

def Needed14_11 : Prop := Band 14 5443200000 840 346 1080000 needed14_11

def needed14_12 : List (ℕ × ℕ) := [(1753568,12216608)]

def Needed14_12 : Prop := Band 14 5443200000 840 217 1080000 needed14_12

def needed14_13 : List (ℕ × ℕ) := [(2092696,9557116)]

def Needed14_13 : Prop := Band 14 5443200000 840 97 1080000 needed14_13

def needed14_14 : List (ℕ × ℕ) := [(2058137,9619757), (9668357,9773657), (9776897,9843317)]

def Needed14_14 : Prop := Band 14 5443200000 840 202 1080000 needed14_14

end SunBands
end

-- SunRasterBands
section
namespace SunRaster
open SunRows SunSupports SunBands Finset

def circle (lo hi : ℕ) := ((1 <<< (hi-lo))-1 : ℕ) <<< lo

theorem bit_circle {lo hi i : ℕ} (hl : lo ≤ i) (hu : i < hi) :
    (circle lo hi).testBit i = true := by
  rw [circle, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

def window (w : ℕ) (p : Panels) (b : ℕ × ℕ) : Bool :=
  let lo := (b.1-w)/p.q
  let hi := (b.2-w)/p.q
  let c := circle lo hi
  w + p.q*lo == b.1 && w + p.q*hi == b.2 && c &&& p.goal == c

theorem represent {w L H Z : ℕ} {p : Panels} {b : ℕ × ℕ}
    (ok : p.ok L H = true)
    (test : window w p b = true)
    (low : b.1 ≤ Z) (high : Z < b.2) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      Z = w + p.off + p.d*x + p.q*y := by
  have hq := ok
  simp only [Panels.ok,Bool.and_eq_true,decide_eq_true_eq] at hq
  have pos := hq.1.1
  simp only [window,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,c⟩,mask⟩ := test
  have lw : w ≤ Z := (Nat.le_add_right _ _).trans (a.le.trans low)
  rw [← a] at low
  rw [← c] at high
  have bot : (b.1-w)/p.q ≤ (Z-w)/p.q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  have top : (Z-w)/p.q < (b.2-w)/p.q := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm]
    omega
  have goal := inside mask (bit_circle bot top)
  obtain ⟨x,y,u,v,e⟩ := Panels.apply ok (Nat.mod_lt (Z-w) pos) goal
  have eq := Nat.mod_add_div (Z-w) p.q
  exact ⟨x,y,u,v,by omega⟩

def guardTest {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) : Prop :=
  ∀ p : Fin k, p.val.Prime → ∀ i : Fin k,
    Nat.gcd P (p.val ^ Nat.log p.val k) ∣ R + i.val →
    p.val ^ (Cap i).factorization p.val ∣ need i

instance {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) :
    Decidable (guardTest P R need) := by unfold guardTest; infer_instance

def Inputs {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Prop :=
  (0 < P ∧ R < P ∧ guardTest P R need ∧ S ≤ (k-1).factorial ∧ S*P ∣ T) ∧
  (∀ i : Fin k, Legal need i (a i)) ∧
  L.sites.all (menu need a l p.d) = true ∧
  H.sites.all (menu need a r p.q) = true ∧
  (ids l L.sites ++ ids r H.sites).Nodup ∧
  (∑ i, a i) + p.d*L.t + p.q*H.t = S ∧
  (∑ i, a i * i.val) + p.d*(l*L.t) + p.q*(r*H.t) = w + p.off

instance {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Decidable (Inputs T P R S w l r need a L H p) := by
  unfold Inputs; infer_instance

theorem bands {k T P R S w l r : ℕ} {need a : Fin k → ℕ}
    {L H : Grid} {p : Panels} {xs : List (ℕ × ℕ)}
    (gl : L.ok = true) (gh : H.ok = true)
    (valid : Inputs T P R S w l r need a L H p)
    (ok : p.ok L.out H.out = true) (all : xs.all (window w p) = true) :
    Band k T P R S xs := by
  obtain ⟨⟨hp,hr,guard,sm,dv⟩,base,ls,hs,nd,sum,mom⟩ := valid
  have cond : Conditions T P R S need :=
    ⟨hp,hr,fun p pr hi => guard ⟨p,hi⟩ pr,sm,dv⟩
  intro b hb
  apply run_of_span cond
  intro Z lo hi
  obtain ⟨x,y,u,v,e⟩ := represent ok (List.all_eq_true.mp all b hb) lo hi
  have good := two gl gh base ls hs nd u v
  rw [sum] at good
  rw [e,← mom]
  convert good using 1
  ring

end SunRaster
end

section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL3 : Grid := ⟨13, 1385, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 674, 699, 799, 809, 839, 863, 899, 944, 959, 971, 1007, 1049, 1079, 1119]), [(2, (.dup 891 .one)), (11, (.dup 891 .one)), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (7, (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 44 (.add 2 (.both (.dup 24 .one) (.add 84 .one)))) (.both (.dup 18 .one) (.add 40 (.dup 58 .one))))))) (.add 8 (.both (.dup 15 (.add 6 (.both (.dup 12 .one) (.add 33 (.both (.dup 27 .one) (.add 57 (.dup 30 .one))))))) (.both (.dup 2 (.add 61 (.dup 56 .one))) (.both (.dup 17 (.add 9 (.dup 46 .one))) (.dup 36 .one)))))) (.add 159 (.both (.both (.dup 24 (.add 8 (.both (.dup 16 (.add 32 .one)) (.both (.dup 36 (.add 132 .one)) (.dup 88 .one))))) (.both (.dup 90 (.add 2 (.both (.dup 18 .one) (.add 63 (.dup 63 .one))))) (.both (.dup 14 (.add 15 .one)) (.both (.dup 30 (.add 160 .one)) (.both (.dup 50 .one) (.add 224 .one)))))) (.add 240 (.both (.dup 240 (.both (.dup 32 .one) (.add 80 (.both (.dup 42 (.add 288 .one)) (.both (.dup 120 .one) (.add 480 .one)))))) (.add 5 (.both (.dup 45 (.both (.dup 225 .one) (.add 495 .one))) (.add 43 (.both (.dup 9 (.add 119 .one)) (.both (.dup 64 (.add 352 .one)) (.both (.dup 77 .one) (.add 632 (.dup 200 .one)))))))))))))), (10, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) (.dup 28 .one)))) (.add 41 (.both (.dup 30 (.both (.dup 9 (.add 3 (.dup 51 .one))) (.both (.dup 8 .one) (.add 18 (.both (.dup 10 .one) (.add 60 .one)))))) (.add 6 (.both (.dup 16 (.dup 64 .one)) (.add 8 (.both (.dup 4 (.add 84 .one)) (.both (.dup 7 .one) (.add 25 .one))))))))) (.add 159 (.both (.both (.dup 144 (.add 20 (.both (.dup 72 (.add 36 (.dup 288 .one))) (.both (.dup 12 .one) (.add 60 (.both (.dup 16 .one) (.add 246 .one))))))) (.both (.dup 15 (.both (.dup 50 .one) (.add 140 (.dup 105 .one)))) (.add 2 (.both (.dup 28 (.add 62 (.both (.dup 126 .one) (.add 448 .one)))) (.both (.dup 81 (.both (.dup 27 .one) (.add 513 .one))) (.add 6 (.both (.dup 128 (.add 152 (.dup 192 .one))) (.both (.dup 32 .one) (.add 112 (.both (.dup 75 (.add 170 .one)) .one)))))))))) (.add 680 (.both (.dup 24 .one) (.add 60 (.both (.dup 30 (.add 150 .one)) (.both (.dup 48 (.add 60 .one)) .one)))))))))], subDigits 0x100000000004000000000000000000001000000000000000000000000000000000000000800000000000000000000000800000000800020000060000000820000040000040000800840020000000020840000000100000000004000002000002000000001000000000000040004000020100000000000000000000020000000000000000800008000000420000040020000000000060002040001000840004000000000840fefeffffffffffffffeffffffffffffffffffffffbfffffff7ffffffffffeff6ffffffff7ff7ffefffff7ffffffffffffffffbfeffff7fffff7ffffffffffffff7efff77ff7fbffffffffffffffbffffffffbfffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffeffffffffffbfffffdfffffdffffffffffffffffffffffbfffbffffffffffffffffffffffffffffdffffffffffffffff7ffff7ffffffbdffffffffdfffffffffffdfffffffffefff7ffffffffffffff7ffff7ffffffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff7ffffffffffffffffffffffffffffffffffffffffffff8 12180 0x800000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000de66ffedffffdf7edbcffdddfffffdfd7fffffefdbdfff3ff77f2fefb7ff6d767f5edfff7ff7f56fff5f7ff7fffdfffff7fff356fdff7ff5df7dfbfff9dfffffb7c7fd779f779f3fbf65ff7bbd5bffb7fffd37bd2098000200002081202002200000000280000010202000c0008090100800808180a1200000000a0000a00008000200000800082802000002200000000420000040080200400800c040820004428400480000c042000000100000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000800000000800020000020000000820000000000000000800800020000000020800000800020000000020000020000000020000000000000000000000100800800000800000000000000000000800000000000000000000000020000400000000000000000000000000000000000000000000000000000000000001000002000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040000040000000040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000040004000000020040000000008000040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800080000000000000080000080000000000000000000000004000000000000000000000000000000000004000df67fffdfffedf7edddffdddfffffdfd7fffffffdfdfff3fff7f2fefb7ff7d7e7f5edfffbff7f57fff5ffff7fffdfffff7fff7d7fdfffffddffffbffffdfffffbff7fdffdff7df7fbf6dffffbd5bffb7ffff37bd000000000000000000000002000002000000000000000000000040004000020000000000000800000080000000000000080000080000000000000000000000004000000020000000001000000000000000004000fffffffffffffffffbfffffdfffffdffffffffffffffffffffffbfffffffffffffffffffbff7ff7fff7ffffffffffffff7fffff7ffffffffffbffbffffffffffbfffffffffffdfffffffffffffdfffffffffb7ff2018000200002081202000220000020280000000002000c00080d0104800828180a1200000000a8000a00008000000000800002802000000200000000020000040080000200800804012000040a400480000c842ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffbfffffffffeffffefffffdffffffffffffffffffffefffffffffffffffffbffffffffffffffffff7fffffffffdfffffdffffffffff7ffff7fffffffdfbfffbffdbfffffffdff9fffffffff6fff7bfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL11 : Grid := ⟨13, 1415, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 674, 699, 755, 767, 799, 809, 863, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1199, 1295]), [(2, (.dup 891 .one)), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (7, (.both (.dup 40 (.add 1 (.both (.both (.dup 6 (.both (.dup 4 (.add 8 .one)) (.dup 22 .one))) (.add 3 (.both (.dup 8 (.add 27 (.dup 88 .one))) (.both (.dup 65 (.add 30 (.dup 100 .one))) (.both (.dup 64 (.add 211 .one)) (.dup 355 .one)))))) (.add 798 (.dup 280 .one))))) (.both (.dup 288 (.add 11 (.both (.dup 60 (.add 24 (.dup 156 .one))) (.both (.dup 15 .one) (.add 78 (.both (.dup 18 (.add 54 .one)) (.both (.dup 198 .one) (.add 582 .one)))))))) (.both (.dup 3 (.both (.dup 24 (.dup 80 .one)) (.add 2 (.dup 12 .one)))) (.add 6 (.both (.dup 14 (.both (.dup 98 (.add 105 .one)) .one)) (.add 2 (.both (.dup 162 (.add 54 (.both (.dup 243 (.add 342 .one)) .one))) (.both (.dup 171 (.dup 495 .one)) (.add 141 (.both (.dup 39 .one) (.add 120 (.both (.dup 77 (.add 178 .one)) (.dup 630 .one)))))))))))))), (3, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.both (.dup 10 (.add 30 .one)) .one))))) (.add 7 (.both (.dup 4 (.add 8 (.dup 20 .one))) (.dup 6 .one)))) (.add 47 (.both (.dup 6 (.both (.dup 2 .one) (.add 16 (.both (.dup 9 (.add 11 .one)) (.both (.dup 18 (.add 80 .one)) (.dup 56 .one)))))) (.add 12 (.both (.dup 12 (.both (.dup 4 (.add 36 .one)) (.dup 68 .one))) (.add 3 (.both (.dup 25 (.add 17 (.dup 55 .one))) .one))))))) (.add 174 (.both (.both (.dup 36 (.add 5 (.both (.dup 9 .one) (.add 72 (.both (.dup 24 (.add 48 .one)) (.dup 132 .one)))))) (.both (.dup 80 (.add 25 (.both (.dup 30 (.add 40 .one)) .one))) (.both (.dup 32 (.add 17 (.dup 208 .one))) (.both (.dup 13 (.add 68 .one)) (.both (.dup 27 (.add 203 .one)) (.both (.dup 35 .one) (.add 140 .one))))))) (.add 273 (.both (.dup 54 (.add 2 (.both (.dup 36 .one) (.add 126 (.dup 180 .one))))) (.both (.dup 64 (.both (.dup 96 (.add 352 .one)) .one)) (.add 32 (.both (.dup 375 (.add 45 (.both (.dup 150 .one) (.add 315 .one)))) (.both (.dup 7 (.add 80 .one)) (.both (.dup 27 (.add 465 .one)) (.both (.dup 28 (.add 192 .one)) (.both (.dup 120 (.add 600 .one)) .one)))))))))))))], subDigits 0x11444411111111111198118919191d191d591d918bc94b135cd13f1f3517e176d93bf49b557979d4b3df3f177779bfe76dbff3bc7ef31797ff7ff2fbded74f4cdfefced001000800000020000000100000000800000000000000000000000000000000000000000000001000000000000000000000040100000000000000000000000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200800200000800000000000000a000200000010282000000200a0020200000008000800004000000000000000108080400000000100200030000200008800004000000000000000000000000000001000a0000a000800200000000000000000800200000000000000200000000000020200000808000000000000000000000000008000000000000000200000000000008020004000000000000800000000000200000000000000010000820000000000000000000000000000000000000000000000000800000000000000000800000000000000000000000000000000000000000000000040020000004000000200040000000000000000000000fff7ffdfffffffffffffffffeff5ffffffffffffdfddfffffdff7ffdfffffffff7ffffffffffffffffffffffffff7fffbffffffffeffdffffffffdffff7fffffffffffffffffffffffffffffffffffffff5ffff70101000208005400108001019308000000400002608200400240900109002c00206804000040410040000042082400c04000401203080c0030400a00a00844038080004050000a88840020802230800000a0000adfffffff7fdfbfffefffffff7fffffffffffffdffffffffffffddfff7dfffff7ffbff7fffdbfffffbfffdfffffffff7ffffffffeffffffffdfbdfffffff7ffffbf7ffffffffffffffffffffffddfbfffffffffffffffffffffffeffffffffffffeffffffffffffffff7fffffffffeffff7fffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffbffff7fffff6ffffffffffffffffffffffffffffffeffffdfffffffffffffffffffffffffffffffffffffffbffffffff7ffffffffff7fffffffffffffffeffff7ffffffffffffffffffffffffffffffffffffffbbffeffffffffdfffffffffffffffffffffffdffffffffffffffdfbfffffffbfffffbfffffffffffff7fffffffffffffffffdfbff7fffff7ffffff7ffffffffffdffffffffffffdfffffffffffffffeffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffff7fffeffffffdffffffffffffffffeffffdffffa9ffcfffffffecffff7ffeebbb9eee6ceeeeece66ee76e6e46264e2a6a26e70b6b4e8a32ec0e0c3e8168906c00b60aa848629480040e88800400890400843810c606800820d042128b1b32010312dff7ff5fffff7ffffffffffffff5ffffffffffefd7dfffffffffdffdfdfffffff7fffffffff7ffffffffffffffef7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffeebbbbeeeeeeeeeeee6fee76e6e6e2e6e6a6e26e74b6b4eca32ec0e2cbe81e8d26c40b64ba86862b4c20e0e8888440189a400c43810ce86801820d042328b1b32a1031afffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffffeffffffffffffdff 6712 0x800004000000000000000000080000000000000000020000000000800000000000000000000000000000000000000000000000000000000100000000000000000000000002000000000000010000000000800000400020000000000000000000000000000004000200000020000000000014020000000000000000020000200000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040020000004000000000040000000000000000000000fee7ffdd7fdfe9ffffffffff6ef5ff7fffffffffdf5dfffffdff4ffd77ffdffff7fff3fffdbfffffffffdfffdfff7f7fbfffbffffeffd7ffdffffdff7f77bffcffffffbffffff57ffbeffffffdffffffff5ffff7210900a20800d40010000101020a000200400012682200400240b00203002c00286804000040410040000042083480c0400040120308040020400a00208844038080004040000a08840000802030801000a00008dfeffffd7fdf39ffef7fffff7cffff7fffffffdfff7ffffffdfddffe7ffff7f7dfbff7fffdb7ffffbfffdfffffffff7fffffbffeffffd7ffdfbdf7ff7ff7bffdff5fffbfeffff7fffbffffffffdfbfffffffffffdfffffffffffafffef7ffffffef7ffffffffffcfff7ffffffffdeffefdfffff7ffbffbffffbfffffbfffffffffefff7ffffffffeffffffffdfbdfffffff7fffebf7fffffefffffffffffffffffdfbfefffffffffffffffffffffebffdf7fffff6fffffffffffffdffffdfffffdffeffeffffdffffffff3fffdffffffffffffffdf7ffffffdffbfffbffff7fffffdffff7fffdffebfdfffffeffff77fffeffffffdffffffffffffffdfffffff7ffffbffffffffffefffffffffffffffd7fdffffffffdffffdffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL2 : Grid := ⟨13, 1385, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 674, 699, 799, 809, 839, 863, 899, 944, 971, 1007, 1079, 1119]), [(2, (.dup 891 .one)), (11, (.dup 891 .one)), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 44 (.add 2 (.both (.dup 24 .one) (.add 84 .one)))) (.both (.dup 18 .one) (.add 40 (.dup 58 .one))))))) (.add 8 (.both (.dup 6 (.both (.dup 11 (.add 55 .one)) (.both (.dup 33 .one) (.add 111 .one)))) (.add 9 (.both (.dup 45 (.both (.dup 9 .one) (.add 27 .one))) (.add 12 (.both (.dup 5 .one) (.add 75 (.both (.dup 7 (.add 23 .one)) .one))))))))) (.add 149 (.both (.both (.dup 120 (.both (.dup 8 (.add 10 .one)) (.both (.dup 16 (.add 50 .one)) (.both (.dup 30 .one) (.add 90 .one))))) (.add 12 (.both (.dup 35 (.add 13 (.both (.dup 14 .one) (.add 140 .one)))) (.both (.dup 4 (.add 90 .one)) (.both (.dup 30 .one) (.add 63 (.dup 99 .one))))))) (.add 234 (.both (.dup 240 (.add 16 (.both (.dup 42 (.add 368 .one)) (.both (.dup 80 .one) (.add 200 (.dup 360 .one)))))) (.both (.dup 45 (.add 21 (.dup 225 .one))) (.both (.dup 64 (.dup 416 .one)) (.add 48 (.both (.dup 9 (.add 135 .one)) (.both (.dup 93 .one) (.add 468 (.both (.dup 180 .one) (.add 380 .one)))))))))))))), (3, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 49 (.both (.dup 4 .one) (.add 14 (.both (.dup 9 (.add 11 .one)) .one))))))) (.add 4 (.both (.dup 8 (.add 22 (.both (.dup 5 .one) (.add 45 (.both (.dup 12 (.add 28 .one)) .one))))) (.both (.dup 9 (.add 11 (.dup 80 .one))) (.both (.dup 18 (.add 40 .one)) .one))))) (.add 125 (.both (.dup 90 (.both (.dup 27 (.add 9 (.dup 153 .one))) (.both (.dup 24 .one) (.add 54 (.both (.dup 30 .one) (.add 180 (.dup 126 .one))))))) (.add 2 (.both (.dup 64 (.both (.dup 32 .one) (.add 128 (.both (.dup 48 (.add 80 .one)) .one)))) (.add 12 (.both (.dup 21 (.add 28 (.dup 336 .one))) (.both (.dup 80 (.add 60 (.dup 232 .one))) (.both (.dup 4 .one) (.add 35 (.both (.dup 26 (.add 149 .one)) (.both (.dup 27 (.add 365 .one)) (.both (.dup 68 .one) (.add 245 .one)))))))))))))) (.add 629 (.both (.both (.dup 3 (.add 42 .one)) (.both (.dup 8 (.add 10 .one)) (.both (.dup 20 (.add 70 .one)) (.dup 126 .one)))) (.add 210 (.both (.dup 15 (.add 105 .one)) (.both (.dup 24 .one) (.add 60 (.both (.dup 30 (.add 150 .one)) (.dup 108 .one))))))))))], subDigits 0x80000000000000000000000000000000000000000001000000081000000000000000000000001000001000000000040000000000000000000000000000000000000000000000200008000000008208000201000000000000000000000000020000000001000000008000000000000000000000000000000000000000000000000000000000000000001000008000800000000000000000ebaafb9bbee36baca2f93893ebbdbebbebaf7b3ffffb7ff6bf77bfedff7f3efbfe7ffffbff7ffffef7fffffffeffffffeffabffffbfffffffffbfffebfffabfffffffedebf9fafbffb7dfd3fbfff3ffefffdffff040000000000100000000000000240004080008000000000000040000000010000000000008000000000080080000004000400000400000000000000400040040080000000000000000000000000000000000000ffffffdffff7ffffffff7df7fffdfefffffffffffffffffffffffffdfffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff7fff7fffffffffffffffff001000000000000009000000000200040080008000000009100040004000010000000000000000000000080000000000000404000000001000000000000040040080000000200000000000000000000001000000fbfffffffffffffffffffffffffdbfffffffff7fffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbfffffbffffffffffffffbfffbfffffffffffffffffffffffffffffffffffffffffff14550464411d94535d06c76c1452414414d084d000048009408840160080c1844184400704800001180008104104004010254c0004000000000400414002540400c0012140645240048202c04400c00109020000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7ffffffffffffff7ffffffff7fffff7ffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffefffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffffffffffffffffffbfffffbffbfdffffffffffffffffffffffeffffffffefffffeffffffffeffffbffffffeffffffffeffffbffbfffffe7fbffbbffcfbffffffefffffefbffbffbfffdff7ffffffffffffffffbffffdbfffffbffffffffbfdfffffffffffbfffffff7fffffffbfffffffffffffff7fffffffffdbfffff7f7f7ffffffff7eff7ffffbfff7fffff7fefffff7ffffff7fff7ffffeffffffffbfbfffbffffefffffffffbfffffffffffffffffdffffffffffffffffffffffefdffff14550464411c94535d06c76c1442414414d084c000048009508840124080c1844184500604800001080008004110004010254c000400001000040041400254040040012140645240048202c04400c00109020000ffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffc 6880 0x400000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000100000000000000000010000000000000000000400000000000000000004000000000000000000000000100000000108000000400000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000800000000800000000000000804004400204000000000000004000004000200800000000000000004000020004004000000024020000000000040000000800000000000000000000020000000000020020200800a00000000210100000c0000000080000000004020000400000000000410004040000000000004400100400004400884000100000400010400000401000080000c0fbfffffffffffffdefffffdffffdbfdfdf777b5ffffffffdefe7bfff3fff7ffff77fefffff7bfdfff7bff7fffeefffbefffbbbfffbffffffffbbffefbbffbfbbff77bfffefffffbfffedbfffffbfeffff7fdff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL4 : Grid := ⟨13, 1231, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1133, 1151, 1199, 1214]), [(13, (.dup 1001 .one)), (2, (.dup 891 .one)), (11, (.dup 891 .one)), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (7, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 59 (.both (.dup 8 (.add 37 .one)) (.both (.dup 18 (.add 87 .one)) (.dup 65 .one))))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 18 (.both (.dup 11 (.add 20 .one)) (.both (.dup 55 .one) (.add 110 .one))))))) (.both (.dup 26 (.dup 63 .one)) (.add 4 (.both (.dup 49 (.dup 121 .one)) (.add 139 .one)))))) (.add 188 (.both (.both (.dup 360 (.add 11 (.both (.dup 24 (.add 16 (.dup 264 .one))) (.both (.dup 90 (.add 70 (.dup 180 .one))) (.both (.dup 8 (.add 80 .one)) (.dup 115 .one)))))) (.both (.dup 64 (.add 3 (.both (.dup 16 (.add 128 .one)) (.dup 704 .one)))) (.both (.dup 28 (.add 35 (.both (.dup 70 (.add 126 .one)) .one))) (.both (.dup 243 (.both (.dup 135 .one) (.add 336 .one))) (.add 21 (.both (.dup 15 .one) (.add 90 (.both (.dup 44 (.add 456 .one)) (.both (.dup 105 .one) (.add 400 (.dup 245 .one))))))))))) (.add 819 (.both (.dup 14 (.add 112 .one)) (.both (.dup 30 (.add 42 .one)) (.both (.dup 48 (.add 144 .one)) .one)))))))), (10, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 3 (.add 7 .one)) (.both (.dup 8 (.add 22 .one)) .one))))) (.add 8 (.both (.dup 3 (.add 12 (.dup 11 .one))) (.both (.dup 6 .one) (.add 27 (.dup 9 .one)))))) (.add 53 (.both (.dup 12 (.add 6 (.both (.dup 40 (.dup 68 .one)) (.add 3 (.both (.dup 21 .one) (.add 45 (.dup 42 .one))))))) (.both (.dup 16 (.both (.dup 10 .one) (.add 90 .one))) (.add 2 (.both (.dup 9 (.add 25 (.dup 45 .one))) (.both (.dup 3 (.add 133 .one)) (.both (.dup 49 .one) (.add 119 .one))))))))) (.add 199 (.both (.both (.dup 24 (.both (.dup 16 .one) (.add 56 (.both (.dup 36 (.add 44 .one)) (.dup 224 .one))))) (.add 10 (.both (.dup 27 (.add 15 (.both (.dup 18 .one) (.add 63 (.dup 90 .one))))) (.both (.dup 16 (.add 174 (.dup 48 .one))) (.both (.dup 30 (.add 110 (.dup 100 .one))) (.dup 276 .one)))))) (.add 312 (.both (.dup 72 (.add 64 (.both (.dup 24 .one) (.add 192 (.both (.dup 108 (.add 132 .one)) .one))))) (.both (.dup 15 (.add 13 (.both (.dup 255 (.add 420 .one)) .one))) (.both (.dup 10 (.add 118 (.dup 170 .one))) (.both (.dup 108 (.add 55 (.dup 189 .one))) (.both (.dup 20 (.add 188 .one)) (.both (.dup 48 .one) (.add 384 (.both (.dup 84 (.add 154 .one)) .one)))))))))))))], addDigits 0x100001100044010000000000000000000000000000000004000000000008080000000000000000100004000000000000000000000000008000000000000001000004000040518500454000806420080118c038489000901808a1404208853000828823428402038810008400018204002000b1a09000402040203000200000280c011022086840008800022080402c000000018900f100805048248205b0106180c30920d10130d0082530c908944a08ccc4c9fbf13b9b8838189820a2aa2e7ed9e8bba9020a8c224ea8b3a9382a8f0bee7f38cbbe3c6f8098beaeb3da4ebe9d2c12432c2000021020040000820000021000008000000200000000000000000000000000040000000000400000000000000000000000000000000000000000000000000000400000400000000000000000000080400804000000000000004002004000000804000000800000800000040000000080800000000000000000002000000000800020100004000c00004000000000080000008004800000000001088024000040208080000c200000800000880000400808008800200000000109008040000844000000000008000000000000000000000000000008001120104020000404080000000200002048a0200208460a42008a1eeb67ae7beb6e76efbfb8e332e66fae7a2eb6fb6acefed63f3aeb56b36eee6e5ee7fbeff632bffffbf3b7eea7ae7a7ffe3bebfef2feeacbef3af6a33ee292e7abca7e32e36dbedb0ef6e329e2fa3e2008024008020000020100000a2080280208000000000a020422012082a82020e0200804020008a0030000000100080000000000000900100000400000200000000000024000224140a480aec60602090a0083508502220aea034c8a000087002905a0080832ca01d828000c4140803200000000000000100000000020000000000040000000000000002000000000000040000000200000200000000040200040000000400002000000000000000000000000080000000000001000400000000000000000000000000000000000000000000000000000012002000000000000000000000800000000000000000000008000001058020000180100000420401040100100000020040010344a00404001000204040040000020021000000000000000000000000000001001000020001020000000000000120000000000000002020000000002001000000020000020000000800000000000000000102000000000008000001000008000000000000000802000100004008008000008000000000800000000000000080001200020000002020040100000000810a040008150200a40004200801000001220480880c00120041400000080004080105041000001000004200003000010008001424008101010050020148a01000020148010200a0090010801040000761000400040900800101058000572c00000100208000182110100800050800081040c4c109893210002a40000000100100004094051144106142502b8140000006008910810200100010040000400181800a40002010800601080020080000840908410a40200804004000010480080008500040050000000024a00000000000000000000040408064000804000840000002000800a04800010000000c83002840000040a80004000080030000200c44411882844000a20041410800001440000000004280080205000010004080004002000002002000010000002240010502010008012a004008deffebfb233dffd895fbbdd713f9e177ce2fd67f74dad32b3e8e691381fbd059aed6877fdaf33df7c74efeb96ff5ddf6ffdb7cfbfd3cf6bf7dfbff6dde9ffe5e997bf7d9bdfd986175b5a703df19d743a081152ecac121128a604acc4486692c18dc3818c12f9af516caf522568f058090297480a010d70260e1204221062049241680a5928b29408108a22801c2cb2b02c502224a2b4789292b603f168e202ad47f8ad5ed1fdff8178f7772d9641a7f7eb7e6fff5f3595ebd6cddf7ff7fd7dab7df77ff5af7fef5ef5fdd3df7f77df7dfdd7fdf7ff7df6dffdf5df7fc3ff7759ffff7fc77dd3f56dffcf7ed7f9ddfedf86fd7f6eb7dd75a34e47be6d5c77af4fe74e25f7dce5b7ff42c4f5317f96143be56c73c7af675f5d55c18d165f44567df5d3ddb1534d46c7c575d41180c36543c7b07d6769f70465b542c257c5bed257f77fff97f5ddfd757dff5577ff9957b5b77f77f75f577923e557953b371fd79ffbfbfffffffbefff7feffbfffffffffffffffffff7fffffffffffffffbffeffffffffdffdf59af9fdbdd7fb99dbdf57528102801820005d88940029e2d98c80290c189069a0f0a2d4b92a687285208038008002e48474901115920b0e94c14861938870980831d05924834108c079c08029289150a0d0866a530026a0d4641bd4080008009348201800827808600901042008408a00000280a4801000420884024102580930c0490010000010400ca29868044a2544c62c64d97c19d94c965d58128550369f6df5d1d434d54675b75d0ac6c872738cf6001c61398e13926850c248e8071e4883096086122141d060410c96812432430120868a28b0402 276 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL10 : Grid := ⟨13, 1415, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 647, 674, 699, 719, 767, 799, 839, 863, 895, 899, 944, 959, 971, 1049, 1119, 1199]), [(2, (.dup 891 .one)), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.dup 40 (.add 1 (.both (.both (.dup 6 (.both (.dup 4 (.add 8 .one)) (.dup 22 .one))) (.add 3 (.both (.dup 8 (.add 27 (.dup 88 .one))) (.both (.dup 65 (.add 30 (.dup 100 .one))) (.both (.dup 64 (.add 211 .one)) (.both (.dup 200 (.add 595 .one)) (.dup 355 .one))))))) (.add 1078 .one)))) (.both (.dup 288 (.add 11 (.both (.dup 60 (.add 24 (.dup 156 .one))) (.both (.dup 15 .one) (.add 78 (.both (.dup 18 (.add 54 .one)) (.both (.dup 198 .one) (.add 582 .one)))))))) (.both (.dup 3 (.both (.dup 24 (.dup 80 .one)) (.add 2 (.dup 12 .one)))) (.add 6 (.both (.dup 14 (.both (.dup 98 (.add 105 .one)) .one)) (.add 2 (.both (.dup 81 (.add 180 (.both (.dup 108 (.add 378 .one)) .one))) (.both (.dup 30 (.add 141 .one)) (.both (.dup 42 (.add 759 .one)) (.both (.dup 43 (.add 396 .one)) (.both (.dup 54 .one) (.add 216 (.dup 300 .one)))))))))))))), (10, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.both (.dup 10 (.add 30 .one)) .one))))) (.add 7 (.both (.dup 4 (.add 8 (.dup 20 .one))) (.dup 6 .one)))) (.add 47 (.both (.dup 6 (.both (.dup 2 .one) (.add 16 (.both (.dup 9 (.add 11 .one)) (.both (.dup 24 (.add 56 .one)) .one))))) (.add 12 (.both (.dup 12 (.both (.dup 4 (.add 36 .one)) (.dup 68 .one))) (.add 3 (.both (.dup 25 (.add 17 (.dup 55 .one))) (.dup 99 .one)))))))) (.add 167 (.both (.both (.dup 24 (.both (.dup 32 .one) (.add 88 (.both (.dup 44 .one) (.add 104 .one))))) (.add 7 (.both (.dup 27 (.add 50 (.both (.dup 18 .one) (.add 63 (.dup 90 .one))))) (.both (.dup 30 (.add 5 (.dup 140 .one))) (.both (.dup 12 (.add 245 .one)) (.both (.dup 14 .one) (.add 65 (.dup 160 .one)))))))) (.add 280 (.both (.dup 108 (.add 92 (.both (.dup 27 .one) (.add 216 (.both (.dup 72 (.add 144 .one)) .one))))) (.both (.dup 288 (.add 32 (.both (.dup 32 .one) (.add 192 .one)))) (.both (.dup 56 (.dup 392 .one)) (.add 2 (.both (.dup 110 (.dup 250 .one)) (.add 36 (.both (.dup 39 .one) (.add 144 (.dup 315 .one))))))))))))))], subDigits 0x10000000000000000400000000020000000000000200000000000400000000000000000000000000040000800000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000102000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000010000000000000000000010000000000100000000200410000010000000800000000000000020000140000800000010100000000008510000000110000010500000000410100110000000002500151100539104500120401414424544910111564d15195500530000080001000000480000002014000000000000010001000001040000000400000000000010000800000000000420000040000000004000080000400000000000000000000000100000000080040020000050800000001000002002000002002004000000000001010001010001040000000400400000000010000800000000000020000440000806004000080008800000400000018400008000402000000080004420804050a0ffffffeffffffffdfffffdffdffbfffffffffffefefffefefffefffffffffbffbfffffffffffffffffffffffffffdffffbbffffffdffbffff7ffffffffffbfffffffffffffffffbfdfffffff7fffbbffffbfaf7fd9abdc9b6ba7c8aeb8f88b3ac89a93d189b89a9998bc989991889d8888888888c8222288004000001000000000000000040000000200000000801000000040000000000000000440200040000004440000400400f9abdc1b7aa7e8beb8fc8bbae89ed2d189b89ab999bc9b9990899d8c98988c88c8223ad9044000091000041050002080045010099600000009a518911112531184518d22409414426544d101d1574d15d95554f3ffffffffffffdffffffffffffffffffffffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffff7fbfffffffffff77fffffffffffff7fffff7fffffffffffffffffffff7fffffdf2000009410012012400402800000410402090021010102010100040410100400400018550414000510000410500410810454188996000400012588d51112539584518d22409414524544910155574d15dd5510f3265423f4955837d1470776c517616d2e76476567664366666f7666777777777777dddd77fffffff7ffffffffffffdffffffffffffdfffffff77feffffffffffffffffffffffffbffdfffffff7fffffffffffbfffd9fffd4b6ee7ec6efdfd997fecde9ad1edbcbbbdd9fdfd99d89ddfc9ac88cdc8c92bae8841b05068a4140904a824a40860c0044c468c4804cc881cc020a000001202b08102a006193002201096000022842171a4ffffff6beffeffeffffbfd7ffffffefffff7fffffffefffffeffffffefeffbffffffffaefffffffeffffffefaffffffffbefeffeefffffffffdaffeaeeffac6efbaffedfbfebefbdbabb6efeeea9b6eae6aaffacffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffbfff7fffffffffffffffbfffffffffffffffffffffffefffffffffffffffdfffffef7fffffffffffffdfffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffeffffffffdfffffffffffffffffffffffffffffffffffffffbffff8 7192 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfffd7ebeeffdfedb7fb7d7fffefbffbfdfeffcefefebdfff7fffbfbefeffbffb7ffe7aafbabfff2fffffbefaffbef7efbabe7766bffbbfffeda772eeeedacea7bae76ddbf6befadbabb6efeaaa9b6ca22aaef0c0000080001000000080000000010000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000000000000400400000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000010802000081010002012000482800010400000000030010002000000040410100000080010510450000110000410500000800410100994000000012508911112531184418d22409410424544910151564d15d9550073f92bf49f7a87e8acf0fc8bbac88a92d58bb99ab998b8d8989888998898988c88c8222add0014000510000410100410010454188910000400002588d11100531584408120409410524544d10155524d35dd5514f3f92bdc1b7a86e8acb8f88bbac89a92d189b09ab898b89898908899889898888888222ad90000000110000010100000000010100914000000012508911110131104418120409414424544d10155564d15d9550473fffffffffeffdfffbffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffff77fffffffffffff77fffffffffffff7fffff7fffffffffffffffffffffffffffdf51f475417461647e6d6513f56c44d941e49ca125d14d67915995df453490c940c10994d145a05061b4140914f820a4886490144dd68c4804cdad1cd131b253111653bda342b4165b7546f11187574d371d74617726d0236491781753070374c537256c2e76476547674767676e7766777777777777dddd78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH12 : Grid := ⟨10, 1887, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(0, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 594 .one))))), (9, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 594 .one))))), (6, (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.both (.dup 80 .one) (.add 560 .one))))), (10, (.both (.dup 44 (.both (.dup 11 (.dup 22 .one)) (.add 869 .one))) (.add 1144 (.both (.dup 352 (.add 77 (.dup 176 .one))) (.both (.dup 66 (.add 165 .one)) (.dup 385 .one)))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 5 .one) (.add 33 (.dup 35 .one)))))) (.add 223 .one)) (.add 895 .one))), (1, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.both (.dup 20 (.add 15 (.dup 40 .one))) (.dup 105 .one)) (.add 175 (.both (.dup 5 (.add 35 .one)) .one))))))], subDigits 0xc718a45799cf779e6ef9d9f7f1f53fd5fe6fdf7f5bfffdffeffdd7ffddfff9df77fdde7fdfffffdecf7fdfefe7bffff779dffff7ffffff7fdfff7feffff7ffffffffffeffffffbff7fff7ff79fffffdfee3effffffddfffffd5effffffdfff7fffddffbdfdf8 19176 0x800200000020000000000000100000000000000000400000002004000008000000000000c00000000428800000200800300008031800000002008400080002938032280148084a409a024acd429aa109b19f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH5 : Grid := ⟨9, 1813, 0, (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1253, 1337, 1673]), [(5, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (9, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (3, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one))) (.add 1115 (.dup 160 .one)))), (8, (.both (.dup 420 (.add 105 (.both (.both (.dup 70 .one) (.add 280 .one)) (.add 1120 .one)))) (.both (.both (.dup 35 (.dup 245 .one)) (.add 70 .one)) (.add 1085 .one)))), (6, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 1119 (.dup 160 .one))))], subDigits 0x200002009080200210800421020200a0204a4010010908821020292100002ca400420630880702f43021421290cc304ac0d817380a1b5084ab61544681282a4212648c2aca1eb5950008f21c39b62ad76c662edff9ce15ceffab70bf6b6b3d7feaefabdd7dfe8de30bb3879d43affee5c43ecfde78a749fb5f70ff3f79eeffbdaffde2fef5f50bfedcfef7bfebffb7a3b776f7c6f4effeff7eeffbf775efffff72ffefff7dffdfeffefbffffb5ffbeeeffffffcf7ff5ffebe77ffbfffff7fefdfebf9fef7fdfeffff7fefbf7f6ffffedffffafaffff7f7ffffdffffeffffffffbffbffef7effef7defffffbffefffffffff7f7fffeffffffefffffffbfffffffffbff7ffffffeffbfffbfffffffbfff6fffffffffffffffffffffffffeffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffdfff7ffffffffffffefffffffffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffedfffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffdffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 9756 0x40000000000000000000000000000000000000000020000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000008000000040000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000040000000000000000000000000000000004000001000000000100000000000400000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000400000000000008000000200400020000000001000000000000084000000001200000040010000040000000000000000004002000008004040000000140000000000000001000000014000004108a080044000000002200000000000000002400800200842000c0000041000020000000020800024001001260400081a0680400104020000420030000000084404084000001000008c3e0008160245a40020081020000210e0000188d00121200020008111020024562640100a2401800440e0a0881a06904406026e916c4814407812b80b20b9411b14e4c6094d844449fc00929cbf309a5a14b1ea666f2e536a561cc26754defa64657a7465b88b5ca4b61eecfcb45308f3b0fb779fadcbfafeeaff6ffedecbff39fefb6f379fef05bf1f6bbcf7ff75fdfed3fc8f767afdfdf7fa6efbffd9fe5e1ddb7fbeff7bfdeffffefff7e7feefb6ddff7ff7dfbefbf7fffff5fbfbffb6effbffffffffffeefebfefbffef7ddfffffeffbfff7ffffffffffbffffdfef7ffd7fffeffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH7 : Grid := ⟨10, 1767, 0, (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(6, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (10, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (7, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one)))), (0, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (4, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 .one)) (.add 65 (.both (.dup 10 .one) (.add 70 (.both (.dup 20 .one) (.add 140 (.dup 40 .one))))))) (.add 555 (.both (.dup 80 .one) (.add 560 (.dup 160 .one))))))], addDigits 0x2240002180082018002082286a1014c400508a0216232605003600042208000a0333004160327064320409121468800c190e3020e020c980c130505a607648873b0833bce02202181404a9a0c2950c548a021088209b9543b7094e9820ce840227ca0961093a0773c8200c43751a7540ad562f3ad46ab76522564d3c233ebbb4dab1bb67faf27b8db242888cf196d253b2a6d97c5aaa26076705bf898f75c985335a7d18971d3b398f8069bd9bff90962aecf3a821114e7e06cfa4137b9646dffb835d1e133ffcbe792d9a3aed91e1fefe5b3c3861e6aa7b2dd2e32ee2da7fbfcb07dbcfebfb81f4c23fa20e8bfe54a9ff97bdfe9a7125be5f61f2d9bf634ba6fbfbabebccabd67b77b6bd25b7f7b6f6eb3fea4b64bfffb03beff79cbf75b6fdbf8ffbad96f8edd7d304bff367c05ff5f67b37da6bdfbffffdf7adbdb27e379f7be456e9adba4f7fd6bfa7bffbb9ff2f25bfdff7bdffbf9bfba4cbcfefb9d766aafb759effe03eca7dbe39efa6f934ffdb2df0fd3cfbefbfffdff0be752ffc79ebbf8f2f87fff6bf6f7eb6ddedf67bef96fbe5affffebfff3dfb7bffbfcff9fbaf4fdfff6fd6ddf6ffdbbef6df6ffff3afb7fbfedafdefd3fb2efedf7fdaeb76beff6fff7bfdbffe7fdfdf7ffb3fffeeffb7b3fbe5deff73969f77f69ffefbebffbb1ffeba7ff7fbfb7ff7bfff9f4effffebade4efbffecfeeffdffffffb7fcf6fffbfef7ff7df7fffffffdffffe757f9c7fffbfffffffffffeffffb7fbffffcfeffeffebdedbffbfffffffffff8b9f7e7eefffbfffb7fffdbffebffefbfbf5feeeaffffb5df7fbbdfffdeffffd6fbffdfdffffbffbffffbfdfbffed3ffbbeeffffffebfaffbeffd7beb77ffdb2fefbffbf7dfffffffffffbd3ffafe7dffbffbff7fbfff5bffbfdfe5bfff6efffffdfeffdfefffeffedfedfafbcffffbfffffbffffff7fff7fffbffbffffeffcfffffbffefff965ff6dffbffffef7ffbebfffefbeffffbaef7efffbfffffff7fffffffeebfdfbfbffbbfffdbffffffedffffffbeffbdfff97ffeff3fffffffffff77bffffffefffffffdffffffffbfffffffffffbbfbfdffffffffdbbfffeff7fbdfefbfffffffffbff77fffb7ff7efffffff77beffedffcf67dfffffffefe5fefffff7ffffffffffbfffffdbfbfefeff3fffffffdfff7fffffffffff7dfffbffbffffffefffffaff7dfffffffeffffffffffffefbffffffcbfdffdb7dffffefbfffbfffffefbffbfffff9fffffffbfffffff7dff7f2fffff75fbffeefcffffffffffbf4ff3fffbfffffffeffffffffffffffeffefbfffdf7fba7bfdffef7ffffbfffeffbfbfdffffefdefffebffffff3effffe5feff75dffbfffffbfff7fff7feff6ff7d3fff7fbffffeb6ffbfff7ffdfbffeef6dffffffffff7ffedfefbfff7dbedffffedffefffffffbffffbffbefffffbfbfff6ffffffffefdffbef9eff7ffffffaefffffffdffefffbffb6ff7fffffe4ffffffbfffffffffffdbfbbff7efffffefffffefffffefffbfffedffeffffffffbffffffffffebfedffffafffffffffef7ffeffffbfdfeeffdfbfbfebfef74ff9faefff9bffeeffffffbbfff7fffffeeffffcff6ffdbbdf2f67ffffffffffd7fffffffb3df6fdffd77b7fffeffebffbffbfffffffd7bffdffbfffdfaffbffbffffb7ff6dbafff7fb7fffffffffbefb6fb6ebfef3dffd7ffbfffb7daeffffefffffdfffffafffdfffbfffff7fcbffbbfbfebffbfeefffedbffffffefeffe389fffbe9feefffdfff79f7fabfffffccffbfcbfdfecffffefdbffeebfdfbf5e6f7df7fffef3e72ff3fffbbef97fff7b7fb7df7beb7ff4ffffffeffb7efafeeffbff6ffedfeffbdfbff7cfef93effffcffbfbffffdffefffbefd7ccfdf7ffffebff7efbff7ffdfffebfcfafff5fd7b7dbb9bffb7fffcff7f3cdffbedfffbffbbefbff8f86ebdfbf5ce7dfcbf7ffe9e1bafbafdbfe7dbffbf63eddfff7df6ffefdbfb2effed3e9ffdeff3cf7f967da7ffffed3bed7ff7ef5ff6ae7edf7efffbbdef9b7fffdedf7dff7f2d9bebdffef42eeefdf4dabfeff6ff18bf8dfffbdfede6dfb5bbcf2d577bf7bbebdd5effb7b76eeb6f9fad73fd7db5ad9f9f7dff83f37df7dfbbab5b3ebfd9fdbfffea9f9bbc3f77fdd22b359aff57f8bd63a2ef1cfffbfdd25f069ad908f82d2ddbebfc9fff7cf6edee9afbe3b3aeeba03d73bfbd04d419bc9b8bd97647d39bc8383563e49cd7b4a273e7ac4c3eb7a352ae3b6ee381b431fb75a2f82a820c3ca0e11eb8412c1618b6c60a0946cbac91de301a51421880ff841860d309293115ac81c7a69871ec90081bf0921501092da06446145eea520985aa071472c30ca449e620b088302064ae2a7004c9251051011e8120b20852000e4c752c0e50488c900de4441830821248142b24024c941c000382512c818208d04104284024a2301783602 1616 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH8 : Grid := ⟨10, 1767, 0, (9, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(5, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (10, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (7, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one)))), (0, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (4, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 .one)) (.add 65 (.both (.dup 10 .one) (.add 70 (.both (.dup 20 .one) (.add 140 (.dup 40 .one))))))) (.add 555 (.both (.dup 80 .one) (.add 560 (.dup 160 .one))))))], addDigits 0x608010001802026204231014602040820002002405002282284810101c0233024344132024003001162a08108e01420821702bc820c306090a7076800613183210a02003d014248962209548153a0c30ad003315802005715264228482820811a060ba4119e93908d8348cf5422a4219508448b2272651449587eacdd48fc6212b487a09c3b03ac63ad3965611f7b29f7bdb829e050264a389215f67e23affeb2d103a2f69ab01783c3e3488b6798c7f187f27563fc64c3f8ce30dc20b3aaa5d3a9135ba0d4d833808eb92f11f730be138134d697b26f3b317b47b44ff6fc55f898b32c2e0d79fe23a63dcedf2d383be2e697baeb6256ae22daeb343feb752abefe1f9f4f45ab7b173bbffdc6a3f9fadf34eba9bb077afde85af1656f5bbaff3ef767fc4fbf2c5f7ddf7e0fbb5fd7b3142aff7f5b9ffaf3eb5fbf63fdea2ecdf13bdbaedb9f75da7b763e9a7e7f9df7faf71fbff7ef3b529fdffdbdbf32f7357ebfd31ffdecfb28fb9d7f973fef37df0fcb77fbfdf9ffef2ffd6b8e637f39fb5bdebbb77ffe7eff8a8e9eeefebaaf7fdaf4dbaaee8ad3f7bfaf7cef93f9bfe7dffffffb53dffcbfefe9fefbffa5fbdb7efdbfedfbfff35faffff7ff85ebefff3ff1ffff7fb73dddeffff1bfbfff56fbbf2fcfffbf2db9ebffe3f47fbffffbfef7e9ed78b7bf37cd7f02f7bf2ef9fbf3babee3fd96f5fffd7fcd9bd6fbbffdb9ffeffcfff6fbfbb7ffefbdfffebfb4ecf6bfbbfe7ff7cfaffcbfa7e7faddbffeef6bbeef6d6ff9fefeff7fbbdf3c6ff7ffffdff5eefb9acff7efbbffbfffefeff8fa76bd73fdd6fbff7ff3ffbebbfd9effffb7fbffbfffffffffff6fdeffee7f7beffbfff8eefd7ffbffbfff6fffdfffffeffbfe4fbffef7ddfff7fbf7fdfdf9f7fbfffebfefbb7ebfffeefbfeefffffefb63fffffdfffcfbfefffff3bfffafffffffffbdf3fdfffffbffefffffffbbeff6fffffffff9ffcf7f7ffbfffeffffffffb76feffefffffffebffbffffffffffffff7bfd7ffe5ff7fffdfffffffad6ffffeffbfffeffffdedf7fffefff7ff7bf7bf7fffffefafffffffefdfffffffffbffffdffbffffffffffffffffffffffffffefffeefffffefbffffffffb7efffffdffffefffdbfbfffefbfffffbf7feffffffffffffffdffffefefffff7ffdffefffffff7eff6bfbbffffedfffffffdfffffffffffffffffffffeeffff6fff7effdfffffffffdffffbffffffb7fffff9fff7bffd7ffff7efffffffe7fbffbfffdeffefffffffff7fffffbfffffff7ffff7ffffffffbfdf7bfffffffffffffeffefffffffbaffffdffffffffffffff7ffeffffefffffdffffffffffffffffffffffff9fffffffffffffffdfffff6fffffff7ffbdffffbfffffbff7fbffffffffffff7ffffffeffffbffffbfffffffeffefffcf7bfdfffffffffffffffffffefff7effb7effffff7fffdffffdfffbffffffffffffffbf79fffbffffffffefdfe7fffffffffffffffbfbfff5fbfffff7ffffffbfdfffffffffffffffe7dffffbffffffbffffeff7bfffdfffffffffffffbffbf7bbffff9fe7ffff7f7ffffffdfdebeffeffffffffff7ffffffffff7fffffffffffffffffff7ffffffffffffffffbabffffefbf6bbffdfeffeffffdffffdefeffcf5ffeeffff6fdfa7ffffffebfffbffffffffffbfafffffaf7fffffffffffff7bffeffafffffffdefffffbfffefffffffeffffffff7f97fffbbeff7fbfbfffffbffdfffffffffffffffeffeffaeeefbffffffdfffffffdefffeffeddcbffffafeffefefffeafdfffffedab9fbef7fefffedffbfffbfffff7bfeffdf7bfbcffffeffffdfdffffff7a3ffebfffffffffff4ffffffffeafeffbe5afbfffffeffffadeffefe7aefffbeffeefff7ebffe7def6ffb7fefffff9cf6ff7fbfffffbffefefdebbfd756ffffffbffbfbfbfdefffffffffefbfb6f8fffffffefbffefffdebfdfffebdffff5fff3fdbffbbfe9fa7ff8ff77dfffffffefcef3ffffa7bfe6ffabd9bf7efdebffefffbbded9f7efbcfd739ffdf8dcfffdff5c5ffffbf757ed7efefff7ff6efdbdfbffeee3ffde6fffbdffab7beafbbfb7bbdf5fce99dfbeeaffe79fd9f7fdf5afdf7f38ee79ff9ed7d7f3ff9b7bc5fafff83ff7fd7fe9aa35ddcf7dff9aeffeecf89bf757bfe7d8d9f1b33793dbfd3ebff9fff79ecadf3027bdb3ffef92d1533eeb899fb752cc79e90f696cb3aec7b22b30d87f78af7bfa3ed7e72f7e9501e6f64ee9dbc36925f6dd8cf838ead80e9398e63398631fda6aa8964ef3691aa701e70669492ff865862f30aa9b886cea1d3b190798898881a908272010035b0c4d51e4cced4c985aa671667800d2c88c664941a3062a0ac2bf206d9e701c5413ec320b878604c860c740c0a50589c9105c5c49a2082100a586b240040dc1c000fe2302c119200d044002c460c8230068960410080062a42010e210124200113080022840100c0101040080c28042000820208010a023000010000500001800002920000000000010040800820000000000410120000000084000042020000000800800010400000002000001080000000000400000000080000000080420040280000000000004000002000000000000000000000000000000000000000000000000000000000000000000000000000004 344 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH6 : Grid := ⟨9, 1813, 0, (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1253, 1337, 1673]), [(4, (.both (.dup 256 (.dup 128 .one)) (.add 896 .one))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (9, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (3, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one))) (.add 1115 (.dup 160 .one)))), (8, (.both (.dup 420 (.add 105 (.both (.both (.dup 70 .one) (.add 280 .one)) (.add 1120 .one)))) (.both (.both (.dup 35 (.dup 245 .one)) (.add 70 .one)) (.add 1085 .one)))), (6, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], subDigits 0x2000020080002002108004010200002000424010118808801020012100022ca4204a042008070ae230216a30904c344ac0481338821b5094a3011446818c2a8050f40712ca1f25952861d00e99b628d634462e8ff806b4c4fbab72bd6a0127f36aefab7d7dda81be0f0b331e01ee5a6ece1c2dde79ee19c21fb0d63d7b63ff17c27fea9a78f7c1ff0dfaac3e2bffdeefa1869ffefdb5affb3efcf59ffbeefbf1ff7a61dff5efbfffdeb6ffdf2bff9e6fff7fffdf7c6efe79eefdff7fb6ff7bfdfbbfe7ef7ff6dffffffffbdff7febfefffdfffaffffff7fdfffff3fffefe7fafdebfffef7f77fdffeefaffefffffffffffffdfff7ef7ff7bfffcfffffaffff7fffffbbbfffffedfffefef6feffffdffffffff7fffeffffffeffffffffffb7ffffffdfffffff7effff7dfffffffffffffffffffffffffefffff7ffffffffffff7fffffffffffffffebefffffffffffffbfffbffffff7fffffffffffffffffffffffffffffff7fffffffffffdfffffffffffefffffffffffffbfff5fffffffffffffffffffffffffffffffffffffffffffffffffffffbffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffdffffffffffffffffffffffffefffffffffbffffffffffefffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffffffffdfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 7028 0x200000000000000000000020000000000020000000000000000000000000000000000000800000000000000000240000002002000000004004000000000000000000000800080000800000200000400000000000000000000000800000000000000000000000000000000000000000000000000000000000100000440000000020000080000000000000000000400802000000000000002000000006000400800200000000000000000000080000004000000000000400000000200000002010000800002000000800004000100000000001000008600000000800000060080040000000000080000000000000000000804000020004001800840004002000806000000000050002008400402c1018000c00100004100280ac82a040100800000080094028408041240408008024800044d0004000a400058004208102860a0430440c022c900189840841528091888804da0029ce11cc2411c0721292c820b0580254a004a06c21425a5c94a807101aa6690e74f161698a024c963cd46eb552ead062bb6677ac9ff9aee3ceeedcd6c99c3bbcff6f076f8a84f71e6b3cf7fd7d7bfdd7fb9ff61aef7dbffe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL12 : Grid := ⟨6, 1188, 4, (0, [0, 1001]), [(5, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) .one)))) (.add 7 (.both (.dup 6 (.dup 28 .one)) (.add 32 .one)))) (.add 44 (.both (.dup 27 (.add 9 (.both (.dup 9 .one) (.add 135 (.both (.dup 90 (.add 99 .one)) (.dup 351 .one)))))) (.both (.dup 30 (.add 60 (.dup 75 .one))) (.both (.dup 3 .one) (.add 95 (.both (.dup 19 (.add 84 .one)) (.both (.dup 26 (.add 346 .one)) (.dup 490 .one))))))))) (.add 944 (.both (.dup 135 .one) (.add 189 .one))))), (2, (.both (.dup 8 (.both (.dup 48 (.add 7 (.both (.dup 16 .one) (.add 104 .one)))) (.both (.dup 1 (.dup 5 .one)) (.add 3 (.both (.dup 15 (.add 23 .one)) .one))))) (.add 2 (.both (.both (.dup 35 (.add 2 (.both (.dup 5 (.add 95 .one)) (.both (.dup 14 (.add 170 .one)) (.dup 275 .one))))) (.both (.dup 18 (.both (.dup 15 .one) (.add 60 (.dup 99 .one)))) (.add 22 (.both (.dup 2 (.add 101 .one)) (.both (.dup 5 .one) (.add 175 (.both (.dup 15 (.add 25 .one)) (.dup 56 .one)))))))) (.add 317 (.both (.dup 576 (.both (.dup 4 .one) (.add 64 (.both (.dup 48 .one) (.add 192 .one))))) (.add 30 (.both (.dup 15 (.add 55 (.dup 120 .one))) (.both (.dup 40 (.add 210 (.dup 240 .one))) (.both (.dup 56 (.add 98 (.dup 252 .one))) (.both (.dup 189 (.add 28 (.dup 297 .one))) (.both (.dup 366 (.add 418 .one)) .one)))))))))))), (0, (.both (.both (.both (.dup 24 (.add 2 (.both (.dup 4 (.add 1 (.dup 52 .one))) (.both (.dup 3 .one) (.add 9 (.both (.dup 9 .one) (.add 36 (.both (.dup 33 .one) (.add 72 .one))))))))) (.both (.dup 5 (.add 1 (.both (.dup 6 (.add 7 .one)) (.both (.dup 33 .one) (.add 133 .one))))) (.both (.dup 58 (.add 4 (.both (.dup 16 (.add 49 .one)) .one))) (.both (.dup 52 (.add 107 .one)) .one)))) (.add 167 (.both (.dup 448 (.add 24 (.both (.dup 128 (.dup 256 .one)) (.add 32 (.both (.dup 48 (.add 288 .one)) .one))))) (.both (.dup 27 (.add 75 (.both (.dup 45 .one) (.add 135 (.both (.dup 162 .one) (.add 567 .one)))))) (.both (.dup 144 (.add 12 (.both (.dup 18 (.add 306 .one)) (.dup 540 .one)))) (.both (.dup 30 (.add 42 (.dup 600 .one))) (.both (.dup 21 .one) (.add 112 (.both (.dup 60 (.add 140 .one)) .one))))))))) (.add 1079 (.both .one (.add 40 (.both (.dup 14 .one) (.add 32 .one))))))), (6, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 11 .one))) (.add 24 (.both (.dup 3 .one) (.add 15 (.both (.dup 6 (.add 8 .one)) (.dup 30 .one))))))) (.add 8 (.both (.dup 1 (.add 11 (.both (.dup 17 (.add 43 .one)) .one))) (.both (.dup 3 (.add 23 .one)) (.both (.dup 6 .one) (.add 51 (.both (.dup 9 (.add 15 .one)) .one))))))) (.add 95 (.both (.dup 12 (.both (.dup 4 .one) (.add 32 (.both (.dup 18 (.add 22 .one)) .one)))) (.add 9 (.both (.dup 15 (.dup 55 .one)) (.add 21 (.both (.dup 9 .one) (.add 18 .one)))))))) (.add 188 (.both (.both (.dup 16 (.add 11 (.both (.dup 24 .one) (.add 120 (.both (.dup 48 (.add 64 .one)) .one))))) (.both (.dup 27 (.add 36 (.both (.dup 18 .one) (.add 63 (.dup 90 .one))))) (.both (.dup 24 (.add 67 (.dup 44 .one))) (.both (.dup 3 .one) (.add 161 (.both (.dup 30 (.add 70 .one)) .one)))))) (.add 297 (.both (.dup 72 (.add 18 (.both (.dup 48 (.add 96 .one)) (.both (.dup 264 .one) (.add 576 .one))))) (.both (.dup 270 (.both (.dup 54 .one) (.add 189 (.dup 189 .one)))) (.add 26 (.both (.dup 160 (.add 128 (.dup 320 .one))) (.both (.dup 4 (.add 384 .one)) (.both (.dup 13 .one) (.add 55 .one))))))))))))], addDigits 0x2e52aaaefbfffffbeffefbfbbffbfbbeffebfffbffbffbfffeffebfffff9bffba4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000400000000000000000000000000000000000004000400400000000000400000010010400000000000004000000000400010004000006400000126ffffffbfbfeffeffeefffbfffeffefbffbfffeffffffffeffffbffbf400040040401000000040000001001040440000441000400000040040001001400000040001011000000000000000000000000000000040000000000000000000000000000040000000001000000000000000000000040040000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040001000000001000000000bfffbefbfbfeffeffffbfffffbeffefbfbbffbfbbefffbfffbffbffbfffeffebffffffbfffefeefbffbffbefffffffbefbfebffffffffffffffbfffefaffbffaffbefbebfffbffbfffffffffffbffffffeffefbfffffffffefffbfffffffffbfffefffbffffffbfffffeffbfffffbeffffffffefbfffffffffffffffffffffefeffbefbffbffbe0000000000010000010000000000000000000000000000000000000000000000000000000000000000000000010010000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000026bffbfffeffeffefbffbfebfffeffffbffbffbeffefaffbffafffeffe0000b80bfbd1ad55510000000400000000000400010010000400000000000000000000000400000400400010010010400001400010000000000400010500410500010014000b90fffd0ad4550040000041001040440000401001400040040040001000400000040040011000000000000000001000040000000000000000000000000000040040000001000000001000000000040000000000040001000000040000000000000000000000000000000000040401001001100040001001040000001000000000000040040bfff07f 4832 0x4b6c940040041400000040140100000001040040041001050041050001001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffff9fffffffd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL9 : Grid := ⟨12, 1339, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 35, 39, 44, 47, 49, 53, 55, 59, 62, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 809, 895, 944, 971, 1007, 1079, 1151]), [(0, (.dup 1001 .one)), (1, (.both (.dup 33 (.both (.dup 77 (.add 11 (.dup 253 .one))) (.both (.dup 231 (.add 220 (.dup 429 .one))) (.both (.dup 154 .one) (.add 781 .one))))) (.add 22 (.both (.dup 77 (.dup 187 .one)) (.add 495 (.both (.dup 66 (.both (.dup 22 .one) (.add 176 (.dup 286 .one)))) (.add 352 .one))))))), (12, (.both (.both (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 99 .one))) (.add 187 .one))) (.add 88 (.dup 66 .one))) (.add 220 (.both (.dup 33 (.both (.dup 22 (.add 44 .one)) (.both (.dup 110 (.add 121 .one)) (.dup 429 .one)))) (.add 165 (.both (.dup 44 .one) (.add 154 (.both (.dup 66 .one) (.add 154 .one)))))))) (.add 759 (.both (.dup 308 (.add 22 (.both (.dup 44 (.add 88 .one)) .one))) (.both (.dup 55 .one) (.add 220 (.both (.dup 66 .one) (.add 165 .one)))))))), (4, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 14 (.both (.dup 9 .one) (.add 27 .one))))) (.add 2 (.both (.dup 20 (.add 7 (.both (.dup 4 (.add 6 .one)) .one))) (.dup 32 .one)))) (.add 71 .one)) (.add 215 .one))), (9, (.both (.both (.both (.dup 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 13 .one))) (.add 4 .one))) (.add 11 (.both (.dup 2 (.add 4 .one)) .one))) (.add 26 (.both (.dup 10 (.add 3 (.both (.dup 2 .one) (.add 5 (.dup 35 .one))))) (.both (.dup 1 (.dup 36 .one)) (.add 29 (.both (.dup 7 (.add 49 .one)) (.both (.dup 25 .one) (.add 79 .one)))))))) (.add 188 (.both (.dup 3 .one) (.add 126 (.dup 45 .one))))))], subDigits 0x1 15660 0x141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH13 : Grid := ⟨7, 1743, 0, (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), [(6, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (7, (.both (.both (.both (.dup 35 .one) (.add 105 .one)) (.add 245 .one)) (.add 525 (.dup 560 .one)))), (0, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (2, (.both (.dup 20 (.add 5 (.both (.both (.dup 10 (.dup 50 .one)) (.add 5 .one)) (.add 110 (.dup 40 .one))))) (.both (.both (.dup 40 (.both (.dup 80 (.add 235 .one)) .one)) (.add 100 (.dup 105 (.dup 210 .one)))) (.add 475 (.both (.dup 160 (.both (.dup 80 .one) (.add 480 .one))) (.add 150 (.both (.dup 180 (.add 630 .one)) (.dup 210 .one)))))))), (4, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0xa098080940843001129040000c01808004010a80c80401108081a4020200602000231001009b315809051018938a2401630044088b40008894325a001080110318a378474988e72d122180a1e303216a10385f771032010cc063da42c00011092e038950101d5a7874c006a10678180239e443190690000340048a22793c01b1c438966d13bda23314a8d146142c1a4c07519c6981c20ac01ea06d2a2f4909ed32287e5920ae1a86d3c17928d1b4eb7957719d49e3d5e090de2a1b1424ec6fedc0415aef4441e12a0e4b5c4c833971f0b073f21dd2a90d7d7bc5c1949d451a0fbc49c82451c190e991b0d4571db537c9beb689928180cd6f1599c3f98ccb58c97839d906f30b579d4b0dc51b4d8849c437d14b05f79b41af3497970b66d47a3e9da6a37c3fe70a95434fc70ca5e2bffdbc1d4298d93edd6c939f76d24f74578f4f69c2ddd2d35837bd4fc163bd2739f7ec1ed79e9536fc9b75fbf8fd1fee381ad5f6fdf0ae9edaea1c1fdd5b6bbe3e07ca59f1f85dcbea756b331fe9995dd805b1d93f8f654d76feafb669fbbf1db6fab1f7afbe2ce651757bce321ed8f7db53f5d566d7dd5edcdcd77ab14364d1db7b7c5fc3f7b2c77a3f15347bfeb23deff5f8faefd957fe35fc97ebe6f5ff79dffbbe5fefdfff7e3aebccf9ae7d7f15fb77ffef3deb7b6e7bfffff5fdbdf48fcdf6f84fdbf5f75dd7335cff3f1b7af1fecf76ffdb3dfdd3fed5ffff3f4f3a73f9efdde1fedf7fddf3fdbd73bbf7a9bf2fdff6cb7b7f1d1f7ff77632e7dedb2715f7ddb7fb6edf7e6f5cfd5ff9edfd7fffa79ffff1bb9f577ef95ffd1f7d72fbaffbf7bdecdfde6fdffefddbfdfe5d3cffdf6c7fbcffcbcbffffd7eef6ff7ef7efcedf9befdbffff57eff5f7ffedfffffffdffbfdefffb9f7f7f597bf5fff7edf7ffef7dffffddfffdde9dfffedf7ffffdf7fefd1f7fffffdeffffff5fdff7f9fe79ffdff737f77fdff5fd9d77f7f9ffffbff5d7bf7fdfdff7ffffffffdfbffffffd7ff5ddfb7ff3ffdffff7feefdfffddfbfd7ff7d77ddfdff7fffffffbdfffffffe7f775ffff4fffde7fddf6fff53bddfdfffffefff9fdfdfddfffffffdedf5fff7fedd35ffdffffffddf7fffdffff7efffffffbfdddef7df75fffbf7ff7fffffeffdff7ffff7ffbfffff75ffffffffdbdffffffffeffbfffffddf7ff7ffff7fffffff777ffffffff7fffffffbff77ffffff5fffffeffff7dffffeffffffffffffdfdfbffffedff3dfffff7ff7ffffbf7ffdfdfdfffffffdf7fffffffffdfffffff7ffffdffffffefffdffffefffdffff7defdfffffdfeffaffffffddfffff77ffffbdfffddffffffffff7bdf7fffffff5f7ffddfffffdffffcffffffffffffdfadfffffffffbdf9f7ef9ffff77bff67fffdbf7fffff7fffff5ffdffff7fffffffbfddf7fffffeff7fdffffffdbffffffeffdf9bfffdd7ff7dffffffffeffff17ffff7cfffff7ffffffd77dff7fffdfffffffdfefffffffff7fdffddfffff7fffffdfdfffff77fffffffffffffffffffff7ffffefdffff74bfefff7dfffcf7ff7ffdff7dffeffffffffdfffdbdfdfff6f7ffbfffff77fb7ffffefffdffff7ffffff7fffffffefff77ffff7ff7f7fdffdffff71fff55feffffffdfffedffdffffffdffffffffdfdffffdefffefffffdfffff5ffdfffdffffdbfffddffffffffebefdf7ffffffdfff7ffffffffffffff7ffdfffffffdfffff7eeffffffddfffeffffffdffdfff7dffff7fdff5fdff4fdffdfffff7dffffffffff74ffff5df7fd7d7ffdfffffdffffdff9fffdffff7f7ffbff7fffdf7ffff7fffffffdfffff7f7eff7f7dffffffdfdfffffffdfdfffdfffebffdffffffffffff3fffff7fffff7cfffffdfddffffbfffff7fffdf5d3f5dfff7df3ffdfffdf7ff7ff7fffdffeffffffffffffffffdffffdffdffff73fe7efff7dfdd1fd9f7fffbfffbbfdf7f7eff7effdffbff7ff7efbffdf6ffffffef57dffffdb7f3ffefffffbfffffff7f797bdbf7fbff79e9ff5f7fffffd77dffcffd7fcbfffdf7edff3be3efed5ffde5e777fffff7ffcffbfcddffbdafffb7dd7ff6ff5f7efffdf79f6df3fedbee677fe57f7edf36ed97fcfbdffffbb1fabfedfefeff9bee75ededcfef5bb8fb9cfff9e0efe6f6d5d7afbc5df1f1fdfd7ec318237a5ed15e7d94bc3f3fcebbdad81e3ffdb4cf2ff43c340bfdd53b5fcd35c8880e1fa5d17739cd7c5add3694d4d0fa0a4cbf61e2cadf0ce2417a4f1b21d8a8012cb541a4057e0b0300c21d6730996723c9b2e6be6d70b14c03ced3b6e193ac011c82c318187dd200c2569780c4c404067248e02601e202100527b074310655200ee1401c010a8273010c3880200006014004000067082d831006c2009a070761880800004042c0182500a648890221008400204a2001002224408084002080281004 788 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH14 : Grid := ⟨7, 1743, 0, (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), [(5, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (7, (.both (.both (.both (.dup 35 .one) (.add 105 .one)) (.add 245 .one)) (.add 525 (.dup 560 .one)))), (0, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (2, (.both (.dup 20 (.add 5 (.both (.both (.dup 10 (.dup 50 .one)) (.add 5 .one)) (.add 110 (.dup 40 .one))))) (.both (.both (.dup 40 (.both (.dup 80 (.add 235 .one)) .one)) (.add 100 (.dup 105 (.dup 210 .one)))) (.add 475 (.both (.dup 160 (.both (.dup 80 .one) (.add 480 .one))) (.add 150 (.both (.dup 180 (.add 630 .one)) (.dup 210 .one)))))))), (4, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0x210000800200200080000110010000001000002000828000080180a04029c20008280200008080000000000080044800000000009008600002400040102011000410041080010000400a000020921000104040b3000002000028020381200a18c3001028080010601000080811889000b11181a056410088024a02003040940920008011010009202a1034e205847cbcc441894a3c8231302512810296b624880a16512038a88710b314903181a43003050d8d0205c0104b0000332a244191792030e4481c822c42411281d061334133fa82940e01b629a28191d3d59954190dc0263728cae823769188552a1945820c412c75c00c0280158a37983101b6d238eb812dc434b647aac5b892478fe4541dd29a217e07d14a5546de5f011567cd622b1fa6e0c11d4d3bd6afeda42ca2b32c1e06b5f79c35c1c683780b462b3a7c1e95d499d82ddb78db532e1aabdd910d108d7e7418cc01eddcf51487e59cb15529b44af103c975905d65a87fcb70986f183099d0d9dd50fed90f0bdbd2dc0bc1b31804a579f424287980cf9bb67c258ffd6136db74bc63367e67fbf0059d3ca95bc78fc9cbfc0375c6e3f97ad7634dee12f5c5b5b57f9d3dba43167d358f59d0d38facf193b9b4bb9fdfb0f85d5f4f85cc78df33a9efd79b9bb3ed7bcda2e3c7f4f5affad9226680f1714d7eed4bfde5d54dcb5ad6b86fb6ce5fa77657fe6579d4770bebfdc78dcf0ddd5e775fa2f5de2f61d3f5ffb17f1b578efdbd6788dfdd19e6c7c4799f17df77cc37bf8ece7df95ef237aff6af0ad7f1d55f1fef75bd9776379a3e8f9ee9f979dd87d7f6ffb58617f5f9df4ff7d3fd7f1f8669ed7c9effa1926f5b67f5f57b89777cf9783d3ffff9df7fddb383fb7fbf7bb8d65f1ed19575f63c5fdad75dffb195ff3becf3bdf1b5d3d195f3d9e5cbb97dedf7bfffd99df7f7efffe4f7ffbfb7f2e7bfffebdfd8f7dee7adf4fb7ec7df9dfc5dcbf6fef9ddff4ffef63ad75feffdf74d5bdfe57d3c9ff6ffd72fdeb3fffcfddffdffbd7f7bcffd7f6ed75de7fdffdefbf3f7e77ddef3ed7f5fdfedf57fdfdf3fbd7fd7dfddddeb6fdfb7f9ff79cef7fbfff7aef7d7ff3eefff5ffdfdfffffffff7df9ff5bffffdfffbe7febdf7ffff7ffbffdf7f3dedfdffdf5feffbbfffdfeff353ff7fcff77fffff9ff7fdfffffdfffdffdfeffffffffffffffffffebffd7fffff7fffff7fffe7ff7ffffffffffffffeffdfffffefdffdff7fffdffffdffffdfebfdffdfbf77fd7ffffdf77fbfffdff9df7fffffbffdfffff7dffdffff3fdfdfff7ffdfffffffdffffffffffffffffff5f7fffffffff7fffffffff7fffffffeff7fff9ffffdffbfdffdfffffffffffdfffffffcfffdfdfffbf7ffffff7fef7ffddff7f7dfffdffffdfffffffffffffdf7ffffffff7bfdffff7fffdfffdffeffffffff7dffffffefff9ffdffff7fffffbdff7f5fffffffdfffffffffffffffffffffeedfffffffdfdffdfffffffffff7fffffffffffdf7dfffdf7fffffffffdfffdfffffdfff7ffddfffffffffffffbf7fffffffffedffdffdfffff6ffbdfefdfffffffffffffffffffdff7ffff7dfffffffdffffffdfffff7dfffffd7fffff7ffffffffffffffffffffffffbf7fffdfdbfff7ffffdffffdbffdffffffffffdffffdffff5ffffdffffff7efdfff7fffffdfff5fffbfffffffefffcfffffefffb7fdfdfdfffffffffdffd6f6df7ffffdfffffffffff77fdfbfffffffd3ffffffefffff7fffffffffcdffeffffffffff7f7fffff7fffffffffff7fffffe5ff7ffdfffffffffdffdfffffffd77fffffddffbffff7f7ffffffffffffffdfdfffffff7ffffffd7ffffffdffffdfd7f7ffffdfffffffff7fd7fff7ffeff5fffdfffbfffffdf7ffdfffbdffffdf9df77ddfffffff7f3fdffdffffcb77fffff7fdfaffff7fdd7f7db7f7fbfffdfffbfcffe3ffffffcfffffeffffffffdfb7ffffffffffdffdffffdffff7f7ffffff7fdffff1f7ffdfffffffffffdfffffffaffbffffdfdfffffffffef7f7ffffffffffdfffffdffddeffedfffffff7ffff75fffffffbf7fff7f9ffbffff56f7dfff7ed7fff7df774ffb7ffffdffb59b7f5feb7fdff7fff7d7fff73f7bd7fffffddedfff59fdf7ffbdedff75febfffbfff7fffd7bf67dffdf7bbf97fdfd1fcff3fe57f7fff5ffdfeffff9fdffdfeebf1775ffdf77edf3eedfffcdddff77bfbfeafedfff4e7dfee7f9dfbfd6e5be8fdfeddffdcfffed3eff7f7fcbff2fbbdffcee779a3fa7e3fd67cfcbc1dbd4e3ddebe3e10e4dccfefdc6d248bef7779dfcb5908af5bb5cdc17538cd7d1bd1aab39ce4fa084eaee172621b1422513a779c2c58d80304bf4180cdfd0fc140ce1f7f6199e721e8b0e49c6d7a294e01ce5b369193ec029da2c33e1858f100c25a9780e4d40c037648623611f70210022790a4618650044ec9c01801228072050e28d030000521402000042508af83100650001a050761880400004242c0102500a608890221008408204a2001002a244080c4002080281004 788 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH9 : Grid := ⟨6, 1841, 0, (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287, 1815]), [(4, (.both (.dup 256 (.dup 128 .one)) (.add 896 .one))), (0, (.both (.dup 132 (.both (.dup 99 .one) (.add 495 (.dup 396 .one)))) (.add 33 (.both (.dup 1089 (.dup 165 .one)) (.add 396 .one))))), (6, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one))) (.add 1115 (.dup 160 .one)))), (5, (.both (.dup 112 (.add 21 (.both (.both (.dup 28 .one) (.add 84 .one)) (.add 308 (.dup 224 .one))))) (.both (.dup 21 (.add 7 (.both (.dup 7 .one) (.add 70 .one)))) (.both (.dup 140 (.add 63 (.dup 210 .one))) .one)))), (1, (.both (.dup 20 (.add 5 (.both (.both (.dup 10 (.dup 50 .one)) (.add 5 .one)) (.add 110 (.dup 40 .one))))) (.both (.dup 80 (.add 235 (.both (.dup 40 .one) (.add 240 (.dup 160 .one))))) (.both (.dup 210 (.add 100 (.both (.dup 105 .one) (.add 525 .one)))) (.both (.dup 40 .one) (.add 955 (.both (.dup 140 (.add 160 .one)) (.both (.dup 240 (.add 480 .one)) .one)))))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 5 .one) (.add 33 (.both (.dup 20 (.add 105 .one)) (.dup 35 .one))))))) (.add 223 (.both (.dup 24 (.add 32 .one)) (.dup 96 .one)))) (.add 447 (.both (.dup 112 .one) (.add 192 .one)))))], subDigits 0x14001012041884000806000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400404000000000001014044000240041104004004040040100004024460040e874601416c64424624054c45160c4626c11677a23c896447c666c356ce5fcff6e6e56f6f5bb5ce776e5edc64ef7e3794f7a6ffe6d7e7f7eedf6f7f9f6b5fffff7fff7ffedff5ffffff7faeffefffedfffffffefffdffffffefeffffefffeffffffdfffffeff7ffffffffdffffffffffff7ffffefffffffffffdffffffffffffffeffffffffffffffffdffffffffffeffffffffffffffffffffdffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 10976 0x400000000000400000000000000000000000000000000000000000000000010001000000000000000000400000400400000000000000000000000000000004040204000000000400000000140000000014000000000400400b401494102000001021041040001000028401200002420500610044c464440410164146561074110f43061235090712500d0000413427484244051547061240084610605a96740471f545991e7455117d855692f3777c59845bd65fc53d5b7449c45f259ff66b6bc7fef48b77fff83f7f8dff9736bffefbbff79d5dfffb77bf7ffdf3ffef4fff56dedffffaffe77ffffdf7fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH3 : Grid := ⟨8, 1544, 3, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 154, 165, 187, 209, 264, 341, 385, 429, 484, 517, 539, 583, 781, 814, 869, 979, 1045, 1089, 1177, 1309]), [(2, (.both (.both (.dup 192 (.dup 16 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 (.dup 240 .one)))), (1, (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 .one))))), (4, (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 .one))))), (0, (.both (.dup 75 (.both (.both (.dup 10 .one) (.add 40 (.dup 15 .one))) (.add 400 .one))) (.add 5 (.both (.both (.dup 20 (.both (.dup 10 .one) (.add 150 .one))) (.add 260 (.dup 90 .one))) (.add 710 .one))))), (8, (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 99 (.dup 22 .one))) (.add 484 (.both (.dup 165 (.dup 825 .one)) (.add 330 (.both (.dup 44 (.add 231 .one)) (.both (.dup 55 .one) (.add 363 .one)))))))), (5, (.both (.both (.both (.dup 30 (.add 5 (.both (.dup 5 .one) (.add 20 (.both (.dup 60 .one) (.add 210 .one)))))) (.both (.dup 15 .one) (.add 75 (.both (.dup 20 (.add 80 .one)) (.dup 55 .one))))) (.add 355 (.both (.dup 45 .one) (.add 120 .one)))) (.add 715 (.dup 360 .one))))], subDigits 0x481000000a001001000820010582808288084184c0016868004d040c681004040402100240040020024000012000401000200000108000080000000000000000000000000000001000000000018001601008c0030c9c0024a8306248040a8b0248bb540d07aca281e395ba729bbb31dfe2b475ee5b553eef5effcebd1f8699a7fdefbffdfafbf99aeffdefdffd7feffffff8fabcfdfffffdffffe77ffff7fbfbffdffffffffffffffffdff7fffbffbffffffbffffffbfffffffffffffffffeffffffffffff7fffffffffffffffffffbffffffdfffbfffffffffffffffffffffffffbfffffffffffffffffffffffffc 14792 0x800000000000000000000000000000000000000000000000000000020100000000000104000000000000000000800000804004004004004000000004000000000020000020020020024128104004000100040140040800000000000000000800804004000044004004004140024000000004421420120000104100008000100100140008000100044844840a34808801904084104164025343004860821121a2052950c100b2a1049449449499418499408f0a24a24b45b48e0ce2da1df3d92db6fa4fbddfdd7e63ed979f7dd7de69f79ff9f6effdbffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH11 : Grid := ⟨8, 1536, 3, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 286, 319, 341, 429, 484, 539, 583, 649, 781, 814, 869, 880, 979, 1045, 1089, 1177, 1309, 1474]), [(4, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 72 (.dup 270 .one)) (.add 207 .one)))) (.add 711 (.dup 180 .one)))), (2, (.both (.both (.dup 192 (.dup 16 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 (.dup 240 .one)))), (5, (.both (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 40 (.dup 15 .one))) (.add 115 .one)) (.add 130 (.both (.dup 540 (.add 45 (.both (.dup 90 .one) (.add 360 .one)))) (.both (.dup 25 .one) (.add 105 (.both (.dup 45 (.add 120 .one)) .one))))))), (8, (.both (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 99 (.both (.dup 22 .one) (.add 66 .one)))) (.add 429 .one)) (.add 814 (.both (.dup 495 (.dup 165 .one)) (.add 231 (.both (.dup 44 .one) (.add 132 .one))))))), (1, (.both (.dup 18 (.add 9 (.dup 54 .one))) (.both (.dup 135 (.both (.dup 36 .one) (.add 216 .one))) (.add 279 .one)))), (0, (.both (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 40 (.both (.dup 15 (.dup 75 .one)) (.add 115 (.dup 20 .one))))) (.add 235 (.dup 30 .one))) (.add 355 (.both (.dup 45 .one) (.add 180 .one)))))], subDigits 0x68024014002c12209401160b200b611601a08b601005a00120d800a008005800000c00000000000000000000000000000000000000000000000000800100100004000048004008800e008801882400840e400480c4691c48551a48992fe14892fe3e8aa9e788ae6f54dbc01a6bec40bff0769b7cf3d96cfffb77bbabf6361bff8bbebfdedfafd7bbfefffbedffdffbfff7fbfffbfeffff7fffffdfffddf7b3fffffffbffffffcffffff7ffffffbffffdffffddffdff9fbfbeffffffffffffffdffebffffffbf7ffff7fffeffff6fbfffffbfffefbffbffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffc 14640 0x400000400000000000002000000000002000010010010010000004002080000400080080080400400400400400400400400002002000102002002000000800800000410000000000010084002484480080c80090080580c00c20400504520500002482080002106402012802814400c10010030814c961820824954a4cc44e44a4410c92427c0241253a53a2265a6d0a99299b9d3c52c54d3693695471df5cb9eb9edbe9f5ab5bbf9b7fb5dffffeff5dfddfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffcbfffff5dffdf6cbfcbff5ff5df2ef2eff75f65ff2ffaeff6f977dfffbaffbffd77ff7fc000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH2 : Grid := ⟨8, 1544, 3, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 165, 187, 209, 253, 264, 319, 341, 429, 484, 517, 539, 649, 781, 814, 869, 880, 979, 1045, 1089, 1177, 1309, 1474]), [(8, (.both (.both (.dup 55 (.both (.dup 11 (.add 22 .one)) (.dup 44 .one))) (.add 11 .one)) (.add 781 (.both (.dup 308 (.dup 88 .one)) (.add 33 (.both (.dup 231 .one) (.add 495 .one))))))), (1, (.both (.dup 270 (.add 9 (.both (.dup 72 .one) (.add 162 .one)))) (.both (.both (.dup 27 (.dup 36 .one)) (.add 135 (.dup 81 .one))) (.add 891 .one)))), (3, (.both (.both (.dup 192 (.dup 16 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 (.dup 240 .one)))), (4, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 (.dup 675 .one))))) (.add 1431 .one))), (5, (.both (.both (.dup 75 (.both (.dup 10 .one) (.add 40 (.both (.dup 15 .one) (.add 360 .one))))) (.add 5 (.both (.dup 20 (.both (.dup 10 .one) (.add 150 .one))) (.add 260 (.dup 90 .one))))) (.add 805 (.dup 270 .one)))), (0, (.both (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 40 (.dup 15 .one))) (.add 115 (.both (.dup 15 .one) (.add 40 (.dup 20 .one))))) (.add 235 (.both (.dup 30 .one) (.add 120 (.dup 45 .one))))))], subDigits 0x4004801120c00c20d30828820c2c9073028808841b412496c8608f49719f1da4ba5b75b75e1dfacdbcfacdadbadbadbef565fef9ead6bf74f6ef7df3dbfe7a6b7fb2fbefbdfbecffddfda75fbdbbdbbffeffffdfffaffeffeffffdfffefbefffff6ff7af7bbffffffffb7ffafbffbffbffbbffffbffbfdffdfffffffffffffffffdfbffaffbffeffffbffbefd6fb7ff7ff7ff7fffff7ffffffffffbffffffffbffbffbffbffbfdfffffdffffffffffffffffffbefffffffffffeff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe 14384 0x400000000000000000000000004000000000000000000000000040008000000400000000000000000002000000000001000000000000000000400000040000004004000200800000000000000008004040200002300000800000818541c00000100280081080114cc041408004108034cd3c0e8518010a1106aa4b10a3a57008e6444d6344ac70fd75943e9faa45db7e5d5fbfdb73e7d5b7ff8d9e7ff9dfeff2fffcffffffffffefffffffffffffffffffffffffffffffdffffdeffffff7ffeffbfff6fffffb7ff7ffbffb7fef7fbfbfbfefd39fbe9bffd3d2fff9bcfbdfdd7dfd7cbefff7dffeffefff5fffffefdc0000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH10 : Grid := ⟨8, 1536, 3, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 253, 264, 286, 319, 385, 429, 484, 517, 539, 583, 649, 814, 869, 880, 1045, 1089, 1177, 1309, 1474]), [(4, (.both (.dup 270 (.add 9 (.both (.dup 72 .one) (.add 162 .one)))) (.both (.both (.dup 27 (.dup 36 .one)) (.add 135 (.dup 81 .one))) (.add 891 .one)))), (3, (.both (.both (.dup 192 (.dup 16 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 (.dup 240 .one)))), (5, (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 40 (.both (.dup 225 (.both (.dup 45 (.add 90 .one)) .one)) (.add 15 (.both (.dup 40 (.add 60 .one)) (.dup 180 .one)))))) (.add 535 (.dup 540 .one)))), (8, (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 99 (.both (.dup 22 .one) (.add 55 .one)))) (.add 781 (.both (.both (.dup 88 (.dup 308 .one)) (.add 33 (.both (.dup 66 (.add 165 .one)) .one))) (.add 528 .one))))), (1, (.both (.dup 270 (.add 9 (.both (.dup 72 .one) (.add 162 .one)))) (.both (.dup 36 (.dup 27 .one)) (.add 135 (.dup 81 .one))))), (0, (.both (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 40 (.dup 15 .one))) (.add 115 (.both (.dup 15 .one) (.add 40 (.dup 20 .one))))) (.add 235 (.both (.dup 30 .one) (.add 120 (.dup 45 .one))))))], subDigits 0x8a4024c044a54a0d0490c50c58a08e3aad26d269ab96b868c4cd6cd5e934b37746b46b6fb7f837b6d9efbb5bb1bb99b5aadb7df7cf2d9afde7feffef9ffbafd7fd6ff7fb3ef7fffdf7db7fffebf6bbebffbf79ff9fcbfdfedffd9fdffdbbdb7ffbdfefffffffffffefbfffffdffdffffff7ff7ff7effff7ff7ffffbffbffbffbffbffbffbffbfdffdffdfffbffffdf7ffbfffffeffeffeffefffff7fffffffffff7fffffffffffffbfffffc 14620 0x4000000000000000000000000000000000000000000000000000400000000004004100004000004120001000020000204000000500080000000000000104040c0080088000080000400000020000018000000400000006420880008000002000100400040200040080090400100442814090805045c004f2720544422400192c861824d23e005fb90534ff849aa1315dc30d55d07016ddaf016cddb4eabdb8ed3b9fdbffb1fbdffb7dcffddff1ffddffbffdbffffffffeffefffdffffffffffffffffffffffffffffffffffffffffffffffffff9fffffcbffdff5ffc9f6fff4bfeff25df4ff2ef25ff65f2effadf76f97ffaffb7fd40000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH4 : Grid := ⟨8, 1589, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 187, 220, 253, 374, 583, 759, 781, 880, 913, 979, 1144, 1177, 1309, 1375, 1474, 1529]), [(5, (.both (.both (.both (.dup 28 .one) (.add 56 (.dup 56 .one))) (.add 196 .one)) (.add 364 (.dup 252 .one)))), (7, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (4, (.both (.both (.dup 27 (.both (.dup 81 .one) (.add 162 .one))) (.add 243 (.dup 108 .one))) (.add 729 .one))), (0, (.both (.both (.dup 55 (.both (.dup 11 (.dup 22 .one)) (.add 44 .one))) (.add 583 .one)) (.add 759 (.both (.dup 396 (.add 22 (.both (.dup 66 (.add 132 .one)) .one))) (.both (.dup 330 (.add 385 .one)) .one))))), (3, (.both (.both (.both (.dup 6 (.both (.dup 3 (.add 2 (.dup 15 .one))) (.both (.dup 1 .one) (.add 35 .one)))) (.add 3 (.both (.dup 18 (.add 50 (.both (.dup 9 .one) (.add 54 .one)))) (.both (.dup 10 .one) (.add 24 (.both (.dup 28 .one) (.add 56 (.both (.dup 75 (.add 84 .one)) .one)))))))) (.add 377 (.both (.dup 18 (.add 108 .one)) .one))) (.add 971 (.dup 162 .one)))), (8, (.both (.both (.both (.dup 2 (.both (.dup 1 (.dup 5 .one)) (.add 11 .one))) (.add 17 (.dup 3 .one))) (.add 23 (.both (.dup 18 (.both (.dup 12 .one) (.add 39 (.dup 45 .one)))) (.add 3 (.both (.dup 1 .one) (.add 29 (.both (.dup 12 (.add 16 .one)) .one))))))) (.add 167 (.both (.dup 21 .one) (.add 48 .one)))))], subDigits 0x5204781a90204a424610180b78b7409c6101020c6d65e15bd0f602833184533f908d6c7a19b0251126181edc079173ea747f3ff5b426ef90dcc5fe15eaebb5916bff5f0ecc69a7d3fff5c9eebcf3fdfcf7ebfefb7886d3fbd7ff7de3fb7cfe7fc9f7aecda7fbedb75bfff7dfeffffafff7ffeffff6fffefbffbfdf7fdfffffdffffbffffffffffffffffffffffdffff8 16040 0x40000000000000040120000000000000200200040000000000000200000000200000000000000000000008000000200000000000000040000001000800000000000200000000000000040000000000004000000000000100000000000000000000000000000008000004008008000800820000020028200800040000001100020000901809300040a4494090812d84c02514d201844a2816120006486184112d06430116d72fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH1 : Grid := ⟨6, 1564, 1, (0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 24, 26, 35, 47, 79, 80, 89, 99, 134, 161, 199, 215, 224, 239, 323, 399, 647, 674, 719, 899, 1079, 1199, 1295, 1349]), [(3, (.both (.both (.both (.dup 16 (.dup 192 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 .one)) (.add 592 (.dup 480 .one)))), (4, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 (.dup 675 .one))))) (.add 1431 .one))), (1, (.both (.both (.dup 135 (.both (.dup 36 .one) (.add 81 .one))) (.add 9 (.both (.dup 18 .one) (.add 54 .one)))) (.add 891 .one))), (0, (.both (.dup 75 (.both (.both (.dup 10 .one) (.add 55 .one)) (.add 400 .one))) (.add 5 (.both (.both (.dup 20 (.both (.dup 10 .one) (.add 150 .one))) (.add 110 (.dup 120 .one))) (.add 1070 .one))))), (5, (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 50 .one)))) (.add 115 (.both (.dup 15 .one) (.add 40 (.both (.dup 20 .one) (.add 80 .one)))))) (.add 1075 (.dup 360 .one)))), (6, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 2 (.both (.dup 6 .one) (.add 12 (.dup 9 .one)))))) (.add 7 (.both (.dup 2 .one) (.add 8 (.dup 4 .one))))) (.add 35 (.both (.dup 4 .one) (.add 12 .one)))) (.add 1079 (.both (.dup 216 .one) (.add 270 .one)))))], subDigits 0x721fbea7fb6f5e140883ffddfff88 10472 0x40000001000000001001a208020000482018a20ba5a34b4617380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL6 : Grid := ⟨12, 1106, 0, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 209, 223, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 449, 503, 539, 559, 566, 629, 639, 671, 755, 799]), [(12, (.dup 572 (.dup 286 (.dup 143 .one)))), (0, (.both (.dup 220 (.add 286 (.both .one (.add 352 (.both (.dup 44 .one) (.add 110 .one)))))) (.both (.both (.dup 22 .one) (.add 209 (.dup 66 .one))) (.add 869 (.dup 165 .one))))), (11, (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 99 .one))) (.add 187 (.both (.dup 33 (.add 77 .one)) .one)))) (.add 88 (.both (.both (.dup 132 (.dup 165 .one)) (.add 66 .one)) (.add 341 (.both (.dup 110 (.dup 220 .one)) (.add 55 .one))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 3 .one) (.add 7 .one))) (.add 13 (.both (.dup 6 .one) (.add 13 (.dup 8 .one))))) (.add 53 (.both (.dup 3 (.add 6 .one)) (.both (.dup 4 (.add 26 .one)) (.dup 16 .one))))) (.add 167 (.both (.dup 12 .one) (.add 72 .one))))), (8, (.both (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 11 .one))) (.add 19 .one))) (.add 8 (.both (.dup 6 .one) (.add 12 .one)))) (.add 27 (.both (.dup 10 (.add 2 (.both (.dup 2 .one) (.add 5 .one)))) (.both (.dup 8 .one) (.add 20 .one))))) (.add 55 (.both (.both (.dup 3 (.add 4 .one)) (.dup 14 .one)) (.add 40 .one)))))], subDigits 0x8 12920 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL5 : Grid := ⟨12, 1117, 0, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 251, 255, 269, 299, 319, 323, 335, 349, 383, 404, 419, 447, 449, 479, 503, 524, 566, 599, 639, 755, 767, 895]), [(12, (.dup 572 (.dup 286 (.dup 143 .one)))), (0, (.both (.both (.both (.dup 22 .one) (.add 143 .one)) (.add 319 .one)) (.add 484 (.both (.dup 297 (.both (.dup 99 .one) (.add 198 .one))) (.add 275 (.both (.dup 44 (.add 110 .one)) (.dup 286 .one))))))), (11, (.both (.both (.dup 44 (.dup 22 (.both (.dup 11 .one) (.add 99 .one)))) (.add 88 (.dup 66 .one))) (.add 187 (.both (.dup 264 (.both (.dup 66 (.dup 132 .one)) (.add 33 (.dup 121 .one)))) (.add 99 (.both (.dup 143 .one) (.add 396 .one))))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 9 .one))) (.add 19 .one))) (.add 8 (.dup 23 .one))) (.add 55 (.both (.dup 4 (.add 24 .one)) (.dup 8 .one)))) (.add 127 (.both (.dup 32 .one) (.add 34 .one))))), (8, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 .one))) (.add 11 (.dup 2 .one))) (.add 14 (.both (.dup 1 (.both (.dup 5 .one) (.add 12 (.dup 8 .one)))) (.add 9 (.both (.dup 3 (.add 18 .one)) (.dup 8 .one)))))) (.add 53 (.dup 9 .one))))], subDigits 0x8 12920 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL13 : Grid := ⟨12, 1127, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 188, 191, 199, 209, 223, 239, 242, 251, 255, 269, 287, 299, 319, 335, 359, 399, 404, 431, 447, 449, 479, 485, 559, 566, 599, 629, 639, 647, 671, 699, 719, 767, 799, 809, 899, 959]), [(0, (.dup 572 (.dup 286 (.dup 143 .one)))), (12, (.both (.both (.dup 11 (.both (.dup 22 (.dup 44 .one)) (.add 88 .one))) (.add 143 (.both (.dup 66 (.both (.dup 33 (.add 44 .one)) .one)) (.add 22 .one)))) (.add 319 (.both (.dup 440 (.both (.dup 22 .one) (.add 110 (.both (.dup 66 (.add 110 .one)) .one)))) (.add 66 (.both (.dup 429 (.both (.dup 33 (.add 66 .one)) .one)) (.add 297 (.dup 407 .one)))))))), (4, (.both (.both (.dup 45 (.add 2 (.dup 32 .one))) (.both (.dup 1 .one) (.add 4 (.both (.dup 4 .one) (.add 65 .one))))) (.add 95 (.both (.dup 66 (.dup 30 .one)) (.add 12 (.both (.dup 4 .one) (.add 12 (.both (.dup 21 (.add 69 .one)) .one)))))))), (9, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 15 (.add 25 .one)) .one)))) (.add 7 (.both (.dup 1 (.add 27 .one)) (.dup 12 .one)))) (.add 59 (.both (.dup 1 (.add 3 .one)) (.dup 10 .one)))) (.add 104 (.both (.dup 30 .one) (.add 63 (.dup 21 .one)))))), (6, (.both (.dup 4 (.dup 2 (.dup 1 .one))) (.add 9 (.dup 2 .one))))], subDigits 0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00009bf9c 7524 0x80000009bf9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL14 : Grid := ⟨12, 1127, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 119, 125, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 719, 755, 767, 809, 863]), [(0, (.dup 572 (.dup 286 (.dup 143 .one)))), (12, (.both (.both (.both (.dup 22 (.dup 44 (.both (.dup 11 .one) (.add 121 .one)))) (.add 88 (.both (.dup 11 (.add 121 .one)) .one))) (.add 286 (.both (.dup 88 (.both (.dup 11 .one) (.add 55 .one))) (.add 198 .one)))) (.add 583 (.both (.dup 286 (.both (.dup 66 (.add 110 .one)) .one)) (.add 99 (.both (.dup 33 (.add 99 (.dup 99 .one))) .one)))))), (4, (.both (.dup 90 (.add 14 (.both (.dup 55 .one) (.add 105 .one)))) (.both (.both (.dup 4 (.both (.dup 28 (.add 79 .one)) .one)) (.add 31 (.both (.dup 22 .one) (.add 64 .one)))) (.add 191 .one)))), (9, (.both (.both (.both (.dup 8 (.both (.dup 1 (.both (.dup 5 .one) (.add 26 .one))) (.add 3 (.both (.dup 4 .one) (.add 28 .one))))) (.add 2 (.both (.dup 2 .one) (.add 15 .one)))) (.add 55 (.both (.dup 4 (.dup 24 .one)) (.add 7 (.both (.dup 1 .one) (.add 7 (.dup 2 .one))))))) (.add 104 (.both (.dup 23 (.dup 7 .one)) (.add 35 (.dup 20 .one)))))), (7, (.both (.both .one (.add 4 (.both (.dup 1 .one) (.add 2 .one)))) (.add 9 (.both (.dup 2 .one) (.add 4 (.both (.dup 1 .one) (.add 2 .one)))))))], subDigits 0x10581 12960 0x10581000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL7 : Grid := ⟨9, 1121, 1, (0, [0, 2, 3, 5, 23, 26, 31, 52, 60, 68, 92, 101, 108, 124, 136, 140, 156, 158, 164, 176, 221, 236, 239, 276, 284, 296, 311, 316, 320, 346, 356, 380, 396, 401, 416, 428, 444, 508, 521, 536, 563, 572, 596, 626, 636, 644, 668, 671, 696, 716, 752, 764, 796, 806, 836, 860, 892, 896, 941, 956, 968, 1004, 1046]), [(9, (.dup 572 (.dup 286 (.dup 143 .one)))), (0, (.both (.both (.both (.dup 4 (.both (.dup 1 (.dup 2 .one)) (.add 9 (.both (.dup 6 .one) (.add 18 (.both (.dup 28 (.add 52 .one)) (.dup 224 .one))))))) (.add 17 (.both (.dup 35 (.add 17 (.both (.dup 70 .one) (.add 154 .one)))) (.both (.dup 8 (.add 38 (.dup 64 .one))) (.both (.dup 120 (.add 142 .one)) .one))))) (.add 383 (.both (.dup 64 .one) (.add 128 .one)))) (.add 639 (.both (.dup 116 .one) (.add 256 .one))))), (8, (.both (.both (.dup 44 (.dup 22 (.both (.dup 11 .one) (.add 99 .one)))) (.add 88 (.dup 66 .one))) (.add 264 .one))), (2, (.both (.dup 60 (.dup 16 .one)) (.add 3 (.both (.dup 7 .one) (.add 9 (.dup 9 .one)))))), (5, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) (.dup 40 .one))))) (.add 7 (.both (.dup 20 (.both (.dup 4 (.add 8 .one)) .one)) (.add 6 .one)))) (.add 53 (.both (.dup 2 (.dup 16 .one)) (.add 6 (.both (.dup 3 .one) (.add 21 .one)))))) (.add 104 (.dup 84 .one))))], subDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 4708 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL8 : Grid := ⟨9, 1121, 1, (0, [0, 7, 28, 41, 83, 101, 119, 153, 193, 218, 245, 263, 281, 308, 313, 353, 371, 393, 413, 425, 441, 479, 497, 518, 533, 553, 560, 593, 633, 641, 665, 668, 693, 713, 749, 761, 793, 803, 833, 857, 889, 893, 938, 953, 965, 1001, 1043, 1073, 1113]), [(9, (.dup 572 (.dup 286 (.dup 143 .one)))), (8, (.both (.both (.dup 11 (.both (.dup 22 (.dup 44 .one)) (.add 88 (.dup 55 .one)))) (.add 121 .one)) (.add 297 .one))), (0, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 2 (.both (.dup 5 (.add 24 .one)) (.both (.dup 6 (.add 12 .one)) (.dup 39 .one)))))) (.add 6 (.both (.dup 8 (.add 1 (.both (.dup 12 (.add 20 .one)) .one))) (.dup 2 .one)))) (.add 95 (.both (.dup 3 (.add 9 .one)) (.both (.dup 16 .one) (.add 44 (.dup 22 .one)))))) (.add 575 .one))), (5, (.both (.both (.dup 4 (.dup 2 (.both (.dup 1 .one) (.add 9 .one)))) (.add 8 (.dup 6 .one))) (.add 17 (.both (.dup 36 (.both (.dup 1 (.add 9 .one)) (.both (.dup 2 .one) (.add 6 .one)))) (.add 12 (.both (.dup 5 (.dup 10 .one)) (.add 18 .one))))))), (3, (.both (.dup 4 (.dup 1 (.dup 2 .one))) (.add 8 (.both (.dup 6 (.both (.dup 1 .one) (.add 3 (.dup 2 .one)))) (.add 19 .one)))))], subDigits 0x400440440044155554aafd6a000000097 10808 0x400440440044155554aafd6a00000009700⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL1 : Grid := ⟨13, 124, 0, (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 39, 41, 44, 49, 53, 59, 74, 79, 83]), [(2, (.dup 81 .one)), (11, (.dup 81 .one)), (13, (.both (.dup 65 (.dup 26 (.dup 13 .one))) (.add 52 .one))), (0, (.dup 52 (.dup 26 (.dup 13 .one)))), (6, (.both (.both (.dup 8 (.both (.dup 2 .one) (.add 18 .one))) (.add 3 (.dup 14 .one))) (.add 38 (.dup 20 .one)))), (1, (.both (.both (.both (.dup 1 (.dup 2 (.dup 4 .one))) (.add 9 .one)) (.add 11 (.both (.dup 10 (.add 2 (.both (.dup 2 (.add 4 .one)) (.dup 11 .one)))) (.dup 9 .one)))) (.add 41 (.both (.both (.dup 3 .one) (.add 6 .one)) (.add 14 (.dup 4 .one))))))], 0x800400000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000800400000000000000000000000000000000000000000⟩


-- Each decision is checked separately by the kernel.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem checkedGrids :
    ((((gridL3.ok = true ∧ (gridL11.ok = true ∧ gridL2.ok = true)) ∧ ((gridL4.ok = true ∧ gridL10.ok = true) ∧ (gridH12.ok = true ∧ gridH5.ok = true))) ∧ ((gridH7.ok = true ∧ (gridH8.ok = true ∧ gridH6.ok = true)) ∧ ((gridL12.ok = true ∧ gridL9.ok = true) ∧ (gridH13.ok = true ∧ gridH14.ok = true)))) ∧ (((gridH9.ok = true ∧ (gridH3.ok = true ∧ gridH11.ok = true)) ∧ ((gridH2.ok = true ∧ gridH10.ok = true) ∧ (gridH4.ok = true ∧ gridH1.ok = true))) ∧ ((gridL6.ok = true ∧ (gridL5.ok = true ∧ gridL13.ok = true)) ∧ ((gridL14.ok = true ∧ gridL7.ok = true) ∧ (gridL8.ok = true ∧ gridL1.ok = true))))) := by
  have hL3 : gridL3.ok = true := by decide +kernel
  have hL11 : gridL11.ok = true := by decide +kernel
  have hL2 : gridL2.ok = true := by decide +kernel
  have hL4 : gridL4.ok = true := by decide +kernel
  have hL10 : gridL10.ok = true := by decide +kernel
  have hH12 : gridH12.ok = true := by decide +kernel
  have hH5 : gridH5.ok = true := by decide +kernel
  have hH7 : gridH7.ok = true := by decide +kernel
  have hH8 : gridH8.ok = true := by decide +kernel
  have hH6 : gridH6.ok = true := by decide +kernel
  have hL12 : gridL12.ok = true := by decide +kernel
  have hL9 : gridL9.ok = true := by decide +kernel
  have hH13 : gridH13.ok = true := by decide +kernel
  have hH14 : gridH14.ok = true := by decide +kernel
  have hH9 : gridH9.ok = true := by decide +kernel
  have hH3 : gridH3.ok = true := by decide +kernel
  have hH11 : gridH11.ok = true := by decide +kernel
  have hH2 : gridH2.ok = true := by decide +kernel
  have hH10 : gridH10.ok = true := by decide +kernel
  have hH4 : gridH4.ok = true := by decide +kernel
  have hH1 : gridH1.ok = true := by decide +kernel
  have hL6 : gridL6.ok = true := by decide +kernel
  have hL5 : gridL5.ok = true := by decide +kernel
  have hL13 : gridL13.ok = true := by decide +kernel
  have hL14 : gridL14.ok = true := by decide +kernel
  have hL7 : gridL7.ok = true := by decide +kernel
  have hL8 : gridL8.ok = true := by decide +kernel
  have hL1 : gridL1.ok = true := by decide +kernel
  exact ⟨⟨⟨⟨hL3, ⟨hL11, hL2⟩⟩, ⟨⟨hL4, hL10⟩, ⟨hH12, hH5⟩⟩⟩, ⟨⟨hH7, ⟨hH8, hH6⟩⟩, ⟨⟨hL12, hL9⟩, ⟨hH13, hH14⟩⟩⟩⟩, ⟨⟨⟨hH9, ⟨hH3, hH11⟩⟩, ⟨⟨hH2, hH10⟩, ⟨hH4, hH1⟩⟩⟩, ⟨⟨hL6, ⟨hL5, hL13⟩⟩, ⟨⟨hL14, hL7⟩, ⟨hL8, hL1⟩⟩⟩⟩⟩

theorem doneL3 : gridL3.ok = true := checkedGrids.1.1.1.1
theorem doneL11 : gridL11.ok = true := checkedGrids.1.1.1.2.1
theorem doneL2 : gridL2.ok = true := checkedGrids.1.1.1.2.2
theorem doneL4 : gridL4.ok = true := checkedGrids.1.1.2.1.1
theorem doneL10 : gridL10.ok = true := checkedGrids.1.1.2.1.2
theorem doneH12 : gridH12.ok = true := checkedGrids.1.1.2.2.1
theorem doneH5 : gridH5.ok = true := checkedGrids.1.1.2.2.2
theorem doneH7 : gridH7.ok = true := checkedGrids.1.2.1.1
theorem doneH8 : gridH8.ok = true := checkedGrids.1.2.1.2.1
theorem doneH6 : gridH6.ok = true := checkedGrids.1.2.1.2.2
theorem doneL12 : gridL12.ok = true := checkedGrids.1.2.2.1.1
theorem doneL9 : gridL9.ok = true := checkedGrids.1.2.2.1.2
theorem doneH13 : gridH13.ok = true := checkedGrids.1.2.2.2.1
theorem doneH14 : gridH14.ok = true := checkedGrids.1.2.2.2.2
theorem doneH9 : gridH9.ok = true := checkedGrids.2.1.1.1
theorem doneH3 : gridH3.ok = true := checkedGrids.2.1.1.2.1
theorem doneH11 : gridH11.ok = true := checkedGrids.2.1.1.2.2
theorem doneH2 : gridH2.ok = true := checkedGrids.2.1.2.1.1
theorem doneH10 : gridH10.ok = true := checkedGrids.2.1.2.1.2
theorem doneH4 : gridH4.ok = true := checkedGrids.2.1.2.2.1
theorem doneH1 : gridH1.ok = true := checkedGrids.2.1.2.2.2
theorem doneL6 : gridL6.ok = true := checkedGrids.2.2.1.1
theorem doneL5 : gridL5.ok = true := checkedGrids.2.2.1.2.1
theorem doneL13 : gridL13.ok = true := checkedGrids.2.2.1.2.2
theorem doneL14 : gridL14.ok = true := checkedGrids.2.2.2.1.1
theorem doneL7 : gridL7.ok = true := checkedGrids.2.2.2.1.2
theorem doneL8 : gridL8.ok = true := checkedGrids.2.2.2.2.1
theorem doneL1 : gridL1.ok = true := checkedGrids.2.2.2.2.2

end SunCheck14
end

-- LocalK14R001
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need1 : Fin 14 → ℕ := ![143, 11, 891, 7, 5, 27, 1, 256, 27, 5, 7, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base1 : Fin 14 → ℕ := ![143, 11, 891, 672, 3360, 6048, 2, 5376, 6048, 3360, 672, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels1 : Panels := ⟨11, 672, 3153030, [166, 179, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404, 1510, 1523], subDigits 0x8 15176 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4694, 4716]), (0x4008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004, [4696, 4707]), (0x2004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002, [4697, 4708]), (0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801, [4698, 4709]), (0x400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400, [4699, 4710]), (0x200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200, [4700, 4711]), (0x100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100, [4701, 4712]), (0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080, [4702, 4713]), (0x40080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040, [4703, 4714]), (0x20040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020, [4704]), (0x10020040000100200400801002004008010020040080000200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010, [4705]), (0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008, [4706])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs1 :
    Inputs 5443200000 840 361 1080000 182263 0 3 need1 base1 gridL1 gridH1 panels1 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows1 : panels1.ok gridL1.out gridH1.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected1 : Needed14_1 :=
  bands doneL1 doneH1 inputs1 rows1
    (xs := needed14_1) (by decide +kernel)

end SunCheck14
end

-- LocalK14R002
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need2 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 1, 256, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base2 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 1, 5376, 6048, 3360, 1, 891, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels2 : Panels := ⟨1, 672, 1037568, [], subDigits 0x4 17656 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000, [1545, 1547, 1548, 1549, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562, 1563]), (0x40000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562]), (0x1000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561]), (0x40000000000000000000000000040000000000000000000000000000000000000000000008000000000000000000000000000000400000000000000400000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562]), (0x40000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1563]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1564]), (0x40000000000000000000000000040000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1563]), (0x800000000000000800000000800000800000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000, [1547, 1549, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562, 1563, 1565]), (0x40000000000000000000000000000000000000000000000000000000000000000008000000, [1547, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563, 1567]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1563]), (0x80000000000000000000000000000000000000, [1547, 1550, 1552, 1553, 1554, 1556, 1557, 1558, 1560, 1562, 1563, 1564, 1567]), (0x200000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1564]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1552, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1566]), (0x80000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000040000000000000000000000000000000000000000, [1547, 1552, 1553, 1555, 1557, 1558, 1559, 1560, 1562, 1563, 1564, 1567, 1569]), (0x1000000000000001000000000000040000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1558, 1560, 1562, 1564]), (0xebaafb9bbee26baca2f93893ebadbe9b8b277b0ffffb7ff4af67bfe93f7f3e7bb67baff8fb7bfcfee7bff7ef3eebffbaefdab3fffbffffefffbbefaebbfdabbbff37bedeaf9badbffb6dbd3fbbbf2ffef6fdff3f, [1548, 1549, 1550, 1551, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1561, 1563, 1567]), (0x1000000000000001000000000001000000000000000040000000000000001000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1552, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1565, 1567]), (0x4000000000000000000000000000000000000000000001000000000080000004000000000000000000001000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1560, 1561, 1563, 1567]), (0x200008000000008208000001000000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000001000008000800000000000000000, [1548, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1560, 1562, 1563, 1568]), (0x104504444114945144064544144000401450004000048000408000100080400400000004000000010000000000000000100100000000000000000001000014000000012100404000000002404000c00100000000, [1548, 1549, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1562, 1563, 1565]), (0x1000000000000000000000000000000000000000000000000001000000, [1548, 1550, 1551, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1563, 1564, 1565]), (0x8040044002040000000000000040000000002008000000000000000040000200000040000000040200000000000400000000000000, [1548, 1550, 1552, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563, 1565]), (0x8000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000, [1548, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1565]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1550, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1563, 1567, 1569]), (0x2020080020000000020010000080000000080000000004020000400000000000010000000000000000004000100400004000084000100000000010400000401000000000c0, [1549, 1551, 1552, 1553, 1554, 1556, 1557, 1558, 1559, 1560, 1561, 1563, 1565, 1567]), (0x40000000040000000000000000000000, [1549, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1563, 1565]), (0x4000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000, [1550, 1551, 1553, 1554, 1555, 1557, 1558, 1559, 1561, 1563, 1564, 1565])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs2 :
    Inputs 5443200000 840 121 1080000 269493 0 1 need2 base2 gridL2 gridH2 panels2 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows2 : panels2.ok gridL2.out gridH2.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected2 : Needed14_2 :=
  bands doneL2 doneH2 inputs2 rows2
    (xs := needed14_2) (by decide +kernel)

end SunCheck14
end

-- LocalK14R003
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need3 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 256, 1, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base3 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 5376, 1, 6048, 3360, 1, 891, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels3 : Panels := ⟨1, 672, 1037568, [], subDigits 0x8 17648 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1550, 1551, 1552, 1554, 1556, 1558, 1560, 1561, 1562, 1563, 1565]), (0x400000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1561, 1562]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000020000000000000000000000000000000000800000000000000000, [1545, 1547, 1549, 1551, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562]), (0x4000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1563]), (0x20000000000000000000008000000000000000020000000000000000000000000000000000000000000, [1545, 1547, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1564]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040000000000000040000000000000000, [1545, 1547, 1549, 1551, 1553, 1555, 1557, 1559, 1560, 1562, 1564, 1565]), (0x20000000000000000000200000000000000, [1545, 1549, 1551, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1563]), (0x2000000000000000000000000000, [1546, 1548, 1549, 1550, 1551, 1552, 1554, 1556, 1557, 1558, 1559, 1560, 1562]), (0x4000, [1546, 1548, 1550, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x400000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1560, 1561, 1562, 1564]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1550, 1552, 1553, 1554, 1556, 1558, 1560, 1561, 1563, 1564, 1565]), (0x200000000000000000000000000000000000000000000000000000000, [1547, 1549, 1550, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x10100000000000000100000000000000000000004000000080000000000100800000000800000100000800000000000000004010000800000800000000000000010008800804000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562]), (0x8000000000000000000200000000000000000020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1563, 1564]), (0x800000000020000000820000000000000000800000000000000020000, [1547, 1549, 1551, 1552, 1553, 1554, 1556, 1558, 1559, 1560, 1561, 1562, 1564]), (0x20000000000000000000000000000000000000000000000000000008000000000000000000000, [1547, 1549, 1551, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1563, 1564]), (0xde66ffedfffedf7ed9cffdddfffffdfd7fffffefdbdfff3ff77f2fefb7ff6d767f5edfff3ff7f56fff5f7df7fffdfffff7fff356fdf77ff5df3dfbfff9dfdbffb7c7fd779f779f3fbf65ff7bbd5bffb7fffd37bd, [1547, 1549, 1551, 1553, 1555, 1556, 1557, 1558, 1560, 1561, 1562, 1563]), (0x40000000000000000000000000, [1547, 1549, 1551, 1553, 1555, 1557, 1559, 1560, 1562, 1563, 1564, 1565]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1552, 1554, 1556, 1558, 1559, 1560, 1562, 1563, 1564]), (0x20000000000000, [1548, 1549, 1551, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562]), (0x2000002000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1550, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562]), (0x80000000000000080000080000000000000000000000004000000000000000000000000000000000000000, [1548, 1550, 1552, 1553, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1565]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1550, 1552, 1554, 1556, 1557, 1558, 1559, 1561, 1562, 1563, 1564]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000, [1549, 1550, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1563]), (0x800020000000020000020000000020000000000000000000000100800800000800000000000000000000800000000000000000000000020000000000000000000000000000000000000000000000000000000, [1549, 1551, 1552, 1553, 1554, 1555, 1557, 1559, 1560, 1561, 1562, 1565]), (0x2010000000002081002000000000000080000000002000c000809000000000808021200000000a000020000000000000000000200200000000000000002000000008000000080080400200004080004800008002, [1549, 1551, 1552, 1554, 1555, 1556, 1557, 1559, 1560, 1561, 1562, 1565]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800, [1549, 1551, 1553, 1554, 1555, 1556, 1558, 1559, 1560, 1561, 1562, 1566]), (0x40, [1549, 1551, 1553, 1555, 1557, 1559, 1560, 1561, 1562, 1563, 1564, 1565]), (0x4000020000000000000000000000000000000000000000000000000000000000000000000000000020000000001000000000000000000000, [1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1564, 1565])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs3 :
    Inputs 5443200000 840 226 1080000 264118 0 1 need3 base3 gridL3 gridH3 panels3 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows3 : panels3.ok gridL3.out gridH3.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected3 : Needed14_3 :=
  bands doneL3 doneH3 inputs3 rows3
    (xs := needed14_3) (by decide +kernel)

end SunCheck14
end

-- LocalK14R004
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need4 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 1792, 1, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base4 : Fin 14 → ℕ := ![143, 7040, 891, 1, 640, 17280, 8960, 1, 17280, 640, 1, 891, 7040, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels4 : Panels := ⟨1, 640, 1016960, [], subDigits 0x1 18244 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000080000000000000800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1591, 1595, 1606]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1595, 1597, 1606]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1590, 1606, 1611]), (0x80000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1592, 1593, 1595]), (0x210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1592, 1596]), (0x4000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1593, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1593, 1610]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1594, 1595, 1598]), (0x80000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1596, 1606]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1599, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1595, 1611]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1596, 1607]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1591, 1599, 1611]), (0x800000000000000000000000000000000000000000000000000000000000001000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1593, 1596, 1599, 1610]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1594, 1595, 1605]), (0x468850210cd60014013102110000504200c0071440010020040001015040400496012412430020860a0830402000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1594, 1596]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1595, 1606, 1610]), (0x2002000000004000040000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1596, 1606]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1596, 1608]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1592, 1608, 1612]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1594, 1604, 1608]), (0x2008800000600000000000000800010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1595, 1596, 1606]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1595, 1609]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1596, 1600, 1604]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1593, 1606, 1611]), (0x2000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1589, 1595, 1596, 1606]), (0x5000000000000000000000000040000000000000000000020000000000000000000000000000000000000000000000000000004000000000400000010800104000000010108000004010000000100401, [1590, 1591, 1592, 1593, 1594]), (0x10, [1590, 1591, 1592, 1599, 1605]), (0x400000, [1590, 1591, 1592, 1608]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1594, 1606]), (0x400000000, [1590, 1591, 1593, 1595, 1607]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1598]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1593, 1604, 1610]), (0x8, [1590, 1591, 1595, 1597, 1607]), (0x40000000000000000000000000000000000000, [1590, 1591, 1595, 1598, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000040000, [1590, 1591, 1595, 1606, 1607]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1591, 1598, 1608]), (0x110000000000400000000000200040000000000000001000000000000002180830004100000000004004229840040a0504c42c24510c00100c000418100540241500401104040100018100, [1590, 1592, 1593, 1594, 1596]), (0x100000000000000000000000000000000000000000, [1590, 1592, 1594, 1599]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1594, 1607]), (0x8000000000, [1590, 1592, 1594, 1608]), (0x800000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000100000000000000108000004000000000, [1590, 1592, 1594, 1610]), (0x100000000000000000000000000001000000000, [1590, 1592, 1595, 1599, 1606]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1604, 1606]), (0x20080000000800000000000000210000000000000000, [1590, 1592, 1596, 1606, 1610]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1606, 1611]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1596, 1612]), (0x800000000000000000000000000000000000020000000000000000000000000000040000000000000000000000000000000, [1590, 1592, 1598, 1606]), (0x100000800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1592, 1599, 1601, 1606]), (0x400000000000000000000000000000000000000000100000000004, [1590, 1592, 1608, 1612]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1590, 1593, 1594, 1595, 1596, 1606]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1593, 1594, 1596, 1606]), (0x4000000000000000000, [1590, 1594, 1595, 1597, 1605, 1607]), (0x2000000, [1590, 1594, 1595, 1597, 1608]), (0x2000000000000000000800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000020801000000200000000000, [1590, 1594, 1595, 1610]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1595, 1611]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1596, 1598]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1596, 1604, 1607]), (0x40000000, [1590, 1594, 1596, 1610]), (0x20000000000000000000, [1590, 1594, 1600, 1610]), (0x20020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1594, 1606, 1610]), (0x200000000000000000000, [1590, 1595, 1606, 1610]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000, [1590, 1598, 1606, 1610]), (0x1000008000010000000004000000008040010410010001400000012010000000000000000140000000000000400400010000010000000000000000000000000010000000000000800002000000000, [1591, 1592, 1593, 1594, 1595]), (0x28000000040008000000000000000000000208040000000080000000000200000004000209001041001009041004101081000001000180001400000200000280080000010000000000000000000, [1591, 1592, 1593, 1594, 1596]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1596, 1600]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1605, 1606]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1608]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1609]), (0x10000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1595, 1596, 1607]), (0x800000, [1591, 1592, 1594, 1595, 1607]), (0x20000000000000008020000000080000008000000000000000000000000002000000000000000000000000000, [1591, 1592, 1594, 1596, 1610]), (0x80000000000000000000000000000000, [1591, 1592, 1594, 1596, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1599]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1594, 1605, 1611]), (0x2000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1596, 1599]), (0x200000000000000000008000000000000000000000002000002080082000000080000080080000000000002000002001000200000002, [1591, 1592, 1595, 1596, 1610]), (0x100000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1605, 1607]), (0x800000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1595, 1606, 1610]), (0x80000000000000000000, [1591, 1592, 1596, 1600, 1610]), (0x2000000000000000000000000000000000000000000000, [1591, 1592, 1596, 1603, 1610]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1597, 1598, 1605]), (0x1000000000000000001000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1598, 1602, 1606]), (0x800000000000000000000000000, [1591, 1592, 1598, 1608]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1599, 1603]), (0x80000000000000000000000000000000000000000000001000000000000000080000000, [1591, 1592, 1599, 1606]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1604, 1605, 1606]), (0x400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1604, 1608]), (0x80000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1605, 1610]), (0x400000000008000000000000000000000000000000000, [1591, 1592, 1607, 1608]), (0x40000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1607, 1611]), (0x200000000000000000000000080000000000000000000000000000000000000000000000000, [1591, 1592, 1608, 1610]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1609, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1595, 1597]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1594, 1597, 1604]), (0x20000000000000000, [1591, 1593, 1594, 1597, 1607]), (0x80000000000000040000000000000000000000000000000000000000000000000000000000000000004000, [1591, 1593, 1594, 1598]), (0x40000000000000000000000000400000000000000000000000, [1591, 1593, 1595, 1608]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1595, 1609]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000002000, [1591, 1593, 1595, 1610]), (0x200000000000800000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1595, 1611]), (0x20000000, [1591, 1593, 1597, 1605, 1607]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1597, 1607, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1599, 1605, 1606]), (0x200000000000000, [1591, 1593, 1599, 1607]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1600, 1605, 1606]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1601, 1605]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1593, 1604, 1608]), (0x40040000000000000, [1591, 1593, 1605, 1606, 1610]), (0x400000000000000000000000000000000000, [1591, 1594, 1595, 1596, 1598]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1594, 1595, 1597, 1604]), (0x40000000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000, [1591, 1594, 1595, 1600, 1602]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1596, 1598, 1600]), (0x2000000000000000000000000000000000000000000, [1591, 1595, 1596, 1611]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1596, 1612]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1597, 1611]), (0x80000000000000000000000000000000000000000000000000000000000000000, [1591, 1595, 1601, 1611]), (0x2000000000000, [1591, 1595, 1610, 1611]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1596, 1599, 1604, 1606]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1596, 1602, 1604, 1606]), (0x10000000000000000000000000000000000000000000000000, [1591, 1596, 1603, 1607]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1598, 1607, 1611]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1598, 1610, 1611]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1599, 1604, 1606, 1611]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1599, 1607, 1611]), (0x2000000008000000000000400000000000800004000000000040400000210000000400008100000000000000000000000000000200000000000000000010080000, [1592, 1593, 1594, 1595, 1596]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1597]), (0x40000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1606]), (0x4000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1595, 1611]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000300000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1596, 1600]), (0x200000000000000000000200000000000000000000000000000000000040000300000000000000000000000000000000000000000000000000008000000, [1592, 1593, 1594, 1596, 1606]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1609]), (0x4000000000000000000000000000800, [1592, 1593, 1594, 1609, 1611]), (0x100010100000000000100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1594, 1610]), (0x100000000002000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000020000, [1592, 1593, 1595, 1599]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1595, 1600, 1606]), (0x20000000000000000000000000000000, [1592, 1593, 1598, 1599, 1606]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1599, 1609]), (0x10000000000000000000000000000000000000000000000000000000000, [1592, 1593, 1608, 1612]), (0x100000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1595, 1599]), (0x20020000000000000000000000000000000000000000000000000000000000000000008000000000000, [1592, 1594, 1595, 1605, 1610]), (0xa00000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1598, 1600]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1598, 1606]), (0x100000000000000000000000000000000000000010200000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000020000000000, [1592, 1594, 1596, 1601]), (0x80000000000000000200020000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000, [1592, 1594, 1596, 1604]), (0x41000010000080001000410002000010001040000100000080000008000901802000001000000000000440000011890000840006000020100885024c41384100142d0080140080004a0810001001240, [1592, 1594, 1596, 1610]), (0x20000000000000000000000000000000000, [1592, 1594, 1596, 1611]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1596, 1612]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1594, 1597, 1606, 1611]), (0x800000000000000000000000000000000000000000, [1592, 1594, 1599, 1610]), (0x800000000, [1592, 1594, 1600, 1608]), (0x4000000000000000000000000, [1592, 1594, 1605, 1609]), (0x10800000000000000000104800000000000000000000800820000022020000000000000000000000000000000000000, [1592, 1594, 1606, 1610]), (0x20000000000000800000000000000000040000000000400000030800000000000000000000200000000020402030000000000000000002002840000000002000000400000000000, [1592, 1594, 1606, 1610, 1611]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1595, 1596, 1604, 1609]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1595, 1599, 1608]), (0x80000000000000000, [1592, 1595, 1606, 1610, 1611]), (0x200000000000000000000000000000000000000, [1592, 1596, 1602, 1605, 1606]), (0x200000000000000000000000000000000000000000000000200000000000000000000000000000000, [1592, 1596, 1602, 1606, 1610]), (0x2000000000000000000000000800000000000000000000000, [1592, 1596, 1603, 1611]), (0x200000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1596, 1604, 1605, 1606]), (0x80000000000000000000000, [1592, 1596, 1606, 1608, 1610]), (0x100000000000000400000000000000000000100000004000000000000000000000008000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000, [1592, 1597, 1599, 1606, 1611]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1598, 1605, 1606]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1599, 1600, 1610, 1611]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1599, 1606, 1610, 1611]), (0x2000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1602, 1606, 1610, 1611]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1592, 1606, 1609, 1611]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1597, 1604]), (0x4000000000000000000000000040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020, [1593, 1594, 1595, 1600, 1602]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1602, 1606]), (0x400000000000000000000000400000000000200000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1595, 1610]), (0x20000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1594, 1600, 1610]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1595, 1597, 1602]), (0x8000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1595, 1597, 1610]), (0x80000000000, [1593, 1597, 1605, 1606, 1610]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1593, 1599, 1604, 1609]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1595, 1597, 1605, 1607]), (0x800000000000000000000000000000000000000000000000000000, [1594, 1595, 1605, 1610]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1597, 1604, 1606, 1610]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1598, 1600, 1602, 1606]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1598, 1606, 1610, 1611]), (0x20000000000000000000000000, [1594, 1599, 1606, 1607]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1600, 1602, 1606, 1610]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080, [1594, 1600, 1605, 1610]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1594, 1605, 1606, 1610])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs4 :
    Inputs 5443200000 840 106 1080000 402856 0 1 need4 base4 gridL4 gridH4 panels4 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows4 : panels4.ok gridL4.out gridH4.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected4 : Needed14_4 :=
  bands doneL4 doneH4 inputs4 rows4
    (xs := needed14_4) (by decide +kernel)

end SunCheck14
end

-- LocalK14R005
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need5 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 1, 256, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base5 : Fin 14 → ℕ := ![3575, 11, 17820, 3780, 1, 2700, 1, 34560, 540, 1, 18900, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels5 : Panels := ⟨1, 540, 1959157, [], subDigits 0x2 18820 0x8000000000000000007fffff000000000000000000003000000000000fffffc0000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3629, 3630, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644, 3645, 3646, 3647, 3648, 3649, 3650, 3651])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs5 :
    Inputs 5443200000 840 25 1080000 693761 1 2 need5 base5 gridL5 gridH5 panels5 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows5 : panels5.ok gridL5.out gridH5.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected5 : Needed14_5 :=
  bands doneL5 doneH5 inputs5 rows5
    (xs := needed14_5) (by decide +kernel)

end SunCheck14
end

-- LocalK14R006
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need6 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 256, 1, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base6 : Fin 14 → ℕ := ![3575, 22, 17820, 3780, 1, 2700, 34560, 1, 540, 1, 18900, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels6 : Panels := ⟨1, 540, 1959157, [], subDigits 0x2 18820 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3629, 3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644, 3645, 3646, 3647, 3648, 3649, 3650, 3651])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs6 :
    Inputs 5443200000 840 130 1080000 659202 1 2 need6 base6 gridL6 gridH6 panels6 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows6 : panels6.ok gridL6.out gridH6.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected6 : Needed14_6 :=
  bands doneL6 doneH6 inputs6 rows6
    (xs := needed14_6) (by decide +kernel)

end SunCheck14
end

-- LocalK14R007
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need7 : Fin 14 → ℕ := ![3575, 77, 891, 1, 1, 675, 1, 256, 189, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base7 : Fin 14 → ℕ := ![3575, 41580, 17820, 4, 1, 2700, 4, 34560, 3780, 1, 2700, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels7 : Panels := ⟨1, 540, 957570, [], subDigits 0x4 17304 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1783, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs7 :
    Inputs 5443200000 840 265 1080000 587913 3 1 need7 base7 gridL7 gridH7 panels7 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows7 : panels7.ok gridL7.out gridH7.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected7 : Needed14_7 :=
  bands doneL7 doneH7 inputs7 rows7
    (xs := needed14_7) (by decide +kernel)

end SunCheck14
end

-- LocalK14R008
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need8 : Fin 14 → ℕ := ![3575, 77, 891, 1, 1, 675, 256, 1, 189, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base8 : Fin 14 → ℕ := ![3575, 41580, 17820, 7, 1, 2700, 34560, 1, 3780, 1, 2700, 17820, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels8 : Panels := ⟨1, 540, 957561, [], subDigits 0x8 17280 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff77f77ff77d55556aa052bffffffed20000000000000000000000000000000000000, [1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792]), (0x8008808800882aaaa955fad400000012dfffffffffffffffffffffffffffffffffffff, [1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs8 :
    Inputs 5443200000 840 370 1080000 553354 3 1 need8 base8 gridL8 gridH8 panels8 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows8 : panels8.ok gridL8.out gridH8.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected8 : Needed14_8 :=
  bands doneL8 doneH8 inputs8 rows8
    (xs := needed14_8) (by decide +kernel)

end SunCheck14
end

-- LocalK14R009
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need9 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 256, 7, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base9 : Fin 14 → ℕ := ![1001, 11, 17820, 2700, 1, 540, 34560, 3780, 2700, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels9 : Panels := ⟨1, 540, 1988280, [], subDigits 0x8 18244 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebf, [3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690, 3691, 3692, 3693, 3694, 3695, 3696, 3697, 3698, 3699, 3700, 3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708, 3709, 3710]), (0x140, [3684, 3685, 3686, 3687, 3688, 3689, 3690, 3691, 3692, 3693, 3694, 3695, 3696, 3697, 3698, 3699, 3700, 3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708, 3709, 3710])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs9 :
    Inputs 5443200000 840 322 1080000 544521 0 2 need9 base9 gridL9 gridH9 panels9 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows9 : panels9.ok gridL9.out gridH9.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected9 : Needed14_9 :=
  bands doneL9 doneH9 inputs9 rows9
    (xs := needed14_9) (by decide +kernel)

end SunCheck14
end

-- LocalK14R010
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need10 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 1, 256, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base10 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 1, 5376, 6048, 3360, 1, 6237, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels10 : Panels := ⟨1, 672, 1032192, [], subDigits 0x2 17544 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000001000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1541, 1542, 1543, 1545, 1546, 1548, 1551, 1552, 1553, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1545, 1546, 1548, 1550, 1552, 1553, 1554, 1555, 1556]), (0x400000400000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1539, 1542, 1543, 1546, 1548, 1549, 1550, 1551, 1553, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1557]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1553, 1556]), (0xd92bd40b6a86c82cb0f8893ac88a92d189b09a9898b89898908899888888888888222288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1554, 1555, 1556]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1546, 1549, 1550, 1551, 1552, 1553, 1556, 1558]), (0x8000000000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1545, 1546, 1547, 1548, 1549, 1553, 1554, 1555, 1556]), (0x40201000000000000000000000000000000000004000400040000000000001001000408000000040000008000000000040000000000000000000000000000000000000000, [1537, 1539, 1541, 1542, 1543, 1544, 1546, 1548, 1549, 1551, 1553, 1556]), (0x600022080181301020264001321242a1042444226020066266220324367323736d44122ba0baf924bebf2eb07db4b769b2be3322973b3fb3252632ace4dac6a69ac425cbd4be9a48ab90eee28a8b2c8228a8a08, [1537, 1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1556]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000000, [1537, 1539, 1541, 1542, 1543, 1546, 1548, 1551, 1552, 1553, 1556, 1559]), (0x40000000000000000000000000000000000000000008000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1556]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1553, 1555, 1556]), (0x800000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1542, 1543, 1544, 1545, 1546, 1549, 1551, 1552, 1553, 1556]), (0x1000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1542, 1543, 1544, 1545, 1546, 1550, 1551, 1552, 1553, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000040000000, [1537, 1542, 1543, 1544, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x400, [1537, 1542, 1543, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1540, 1545, 1546, 1547, 1548, 1549, 1553, 1555, 1556, 1558]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1542, 1543, 1544, 1545, 1546, 1547, 1551, 1552, 1553, 1554]), (0x200400000000000000000100000100000000000000000000000000000000000000002000000000000000000008000000000000000000000000000000000000008000000000004000, [1539, 1540, 1541, 1542, 1543, 1545, 1547, 1548, 1549, 1550, 1553, 1557, 1558]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1542, 1543, 1544, 1545, 1547, 1548, 1549, 1550, 1552, 1553, 1557]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1542, 1547, 1548, 1549, 1550, 1552, 1556, 1557, 1558]), (0x10000000000000000000000000000000000000, [1539, 1541, 1542, 1543, 1544, 1545, 1546, 1548, 1551, 1552, 1553, 1554, 1556]), (0x2000000000, [1539, 1541, 1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1553, 1556, 1557, 1562]), (0x4000000, [1539, 1541, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1553, 1556]), (0x1000000000000, [1539, 1541, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1556]), (0x500140004004400501104504000800640421044040240040144241240041400109840041a05060a4140904a820840860800444408c0804c408040020a000001202308102200209100220100200000200202104, [1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1551, 1553, 1556]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1541, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1556, 1560]), (0x40000000000000000200000000040000000000001000040000000000000000000080000000008000000000000000000200000000080200000000000000000000000000000000, [1539, 1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1542, 1543, 1544, 1545, 1546, 1548, 1551, 1552, 1553, 1554, 1556]), (0x40000000000000000000000000000000000, [1539, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x400000000000000000000000000000000000000000000000000000000000, [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1553, 1558]), (0x1000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000, [1540, 1541, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1550, 1552, 1553, 1555]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1540, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555]), (0x200000000000000000000000, [1540, 1542, 1543, 1545, 1546, 1547, 1548, 1549, 1550, 1553, 1555, 1561]), (0x8000000020000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000400000000000000000000000000, [1540, 1542, 1543, 1546, 1547, 1548, 1549, 1550, 1553, 1555, 1556]), (0x20000000000000000000000000000000000000004000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1547, 1548, 1549, 1550, 1551, 1553, 1556]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1547, 1548, 1549, 1550, 1551, 1556, 1559]), (0x1000000001000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1551, 1552, 1553, 1554, 1556]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000000040000000000000400000400000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x1000000000000080000000000000000000000000000000001010000000000051000000010000001010000000001010011000000000250011110013110440012040141002454491010152091519140053, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1556]), (0x40000000000000000000000010000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1548, 1549, 1551, 1552, 1553, 1554, 1556, 1562]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000010000, [1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1556]), (0x80400000000000880000000000000800000800000000000000000000080000020, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1557]), (0x400000000000000, [1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1553, 1556]), (0x1000000000000000000000000000000000000000000000000000000000000000000040000000000000000000, [1542, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1554, 1555, 1556]), (0x40000000000, [1542, 1543, 1545, 1546, 1547, 1549, 1551, 1552, 1553, 1554, 1555, 1559]), (0x4000000000000, [1542, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1559]), (0x100000000000000000000040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x4000000000000000000000000000000000000000000000000000000000000000001080, [1543, 1544, 1545, 1546, 1547, 1549, 1551, 1552, 1553, 1554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs10 :
    Inputs 5443200000 840 241 1080000 328299 0 1 need10 base10 gridL10 gridH10 panels10 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows10 : panels10.ok gridL10.out gridH10.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected10 : Needed14_10 :=
  bands doneL10 doneH10 inputs10 rows10
    (xs := needed14_10) (by decide +kernel)

end SunCheck14
end

-- LocalK14R011
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need11 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 256, 1, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base11 : Fin 14 → ℕ := ![143, 7392, 891, 1, 3360, 6048, 5376, 1, 6048, 3360, 1, 6237, 7392, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels11 : Panels := ⟨1, 672, 1032192, [], subDigits 0x2 17588 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1537, 1540, 1541, 1543, 1544, 1545, 1546, 1547, 1550, 1553, 1554]), (0x40000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1537, 1541, 1543, 1544, 1545, 1546, 1547, 1550, 1553, 1554]), (0x200000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1538, 1543, 1544, 1545, 1546, 1547, 1551, 1552, 1553]), (0x8000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1552, 1553]), (0x28020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1536, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1554]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000, [1537, 1538, 1539, 1540, 1542, 1544, 1545, 1546, 1547, 1548]), (0x4000000000000000000000000000000000000000, [1537, 1538, 1540, 1542, 1544, 1545, 1546, 1548, 1550, 1551, 1556, 1559]), (0x100000000000000000000000000000000000000010000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000, [1537, 1538, 1541, 1542, 1544, 1545, 1546, 1547, 1548, 1551, 1554, 1555]), (0x800000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000, [1537, 1538, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1554]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1540, 1541, 1542, 1544, 1545, 1546, 1547, 1548, 1549, 1550]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1540, 1541, 1543, 1545, 1546, 1547, 1548, 1549, 1551, 1553, 1556]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1537, 1539, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1554]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000, [1537, 1540, 1541, 1544, 1545, 1546, 1547, 1549, 1551, 1553, 1555]), (0x80000000000800000000000000000000800000000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1553, 1554]), (0x80000000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1555]), (0x20000000000000000000000000000000000000000000000000000000001000000000000000000000, [1537, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1562]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [1537, 1541, 1543, 1544, 1546, 1548, 1550, 1551, 1553, 1554, 1561]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000800000020000000000000000000000000020000000000000000000000000000000000000000000, [1537, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1539, 1540, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553]), (0x10000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1539, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1554]), (0x400010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000400000000000000000000000000000000000000000000000000000, [1538, 1539, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555, 1556]), (0x4000000000000000000080000000000000000020000000000800000000000000000000000000000000000000000000, [1538, 1539, 1542, 1543, 1545, 1546, 1547, 1548, 1550, 1552, 1555, 1556]), (0x10000000000000000000000000000000000000000000000000000400000000000, [1538, 1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553]), (0x100000000000000000000000000000000000000000000000000000000000000000001000000000, [1538, 1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1554, 1562]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1538, 1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553]), (0x1000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1540, 1541, 1543, 1544, 1545, 1546, 1547, 1548, 1551, 1553, 1554, 1561]), (0x20000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000, [1539, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1554, 1556]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1539, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x200000000000000000000020000000000000000000000000000000000000, [1539, 1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554]), (0x4000000000000000000000000000000000000000000000000000000000000000, [1540, 1544, 1545, 1546, 1547, 1548, 1550, 1551, 1552, 1553, 1554, 1556]), (0x200000000000000000000000000, [1541, 1542, 1543, 1544, 1546, 1547, 1548, 1549, 1550, 1552, 1554, 1556]), (0x10000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1541, 1542, 1543, 1544, 1546, 1548, 1549, 1550, 1551, 1552, 1554]), (0x20000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000100000000000200000040020000004000000000040000000000000000a00008, [1541, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x400000000000000000000000000000000000000000000000000000000000000080000000000000000000000020000000000000, [1542, 1543, 1544, 1545, 1546, 1547, 1548, 1550, 1552, 1553, 1555, 1556, 1562]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1562]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1546, 1549, 1550, 1551, 1552, 1553]), (0x10000000000000000000000000000000000000000000000000000002, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1553, 1554]), (0x100000000000000000000000000000000000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000, [1542, 1543, 1544, 1545, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1561]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1542, 1543, 1544, 1545, 1549, 1550, 1551, 1552, 1553, 1554, 1562]), (0x800a00000800000000000000a00000000001000200000000000020000000008000000000000000000000000008000000000000000000000000000008000000000000000000000000000000000000000000000, [1543, 1544, 1545, 1546, 1547, 1550, 1551, 1552, 1553, 1554]), (0xdee7ff5d7fdf29ffcf7ffeff6cf5ff7fffffffcfd75dfffffdfd4ffc75ffd7f7d7bff3fffdb7feffbfffdfffdf6f7f7fbdffbfeebeffd7ffcfbdf5ff7f779ffcbf5fffbfeffff57ffbefdffffdcfbfefff5ffff5, [1543, 1544, 1545, 1546, 1548, 1550, 1551, 1552, 1553, 1554]), (0x20000000000000000000, [1544, 1545, 1546, 1547, 1548, 1551, 1552, 1553, 1554, 1555])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs11 :
    Inputs 5443200000 840 346 1080000 322924 0 1 need11 base11 gridL11 gridH11 panels11 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows11 : panels11.ok gridL11.out gridH11.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected11 : Needed14_11 :=
  bands doneL11 doneH11 inputs11 rows11
    (xs := needed14_11) (by decide +kernel)

end SunCheck14
end

-- LocalK14R012
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need12 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 1, 1792, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base12 : Fin 14 → ℕ := ![1001, 5940, 17820, 2700, 1, 540, 1, 1792, 2700, 1, 1, 17820, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels12 : Panels := ⟨1, 540, 1018980, [], subDigits 0x4 21880 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4b6c900000000000000000000000000000000000000000000000000000000, [1888, 1889, 1890, 1901, 1902]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1895, 1896, 1897, 1901]), (0xbfff06f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1895, 1901, 1902]), (0x40000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1896, 1897, 1898, 1901]), (0x1000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1896, 1898, 1901, 1904]), (0xb80bfbd0ad4550000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1898, 1901, 1902]), (0x400000000000000000000000440000400000000000040000000000000000000000001000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1901, 1905]), (0x400000040000000000040000001001040000000000000400000000040001000400000040000010000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1897, 1905, 1906]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1898, 1900, 1901, 1902]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1898, 1900, 1901, 1905]), (0x2e52aaaefbfffffbeffefbfbbffbfbbeffebfffbffbffbfffeffebfffff9bffba480000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1901, 1902, 1908]), (0x40000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1901, 1904, 1905]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1888, 1889, 1904, 1905, 1906]), (0x400000000100000000001000000000000000000000000000, [1889, 1890, 1896, 1899, 1901, 1902]), (0x40000000000000000000000000000000000000000000000000, [1889, 1890, 1896, 1899, 1907]), (0x1000000000000000000, [1889, 1890, 1896, 1901, 1902, 1903]), (0x40000000000000000000000000, [1889, 1890, 1896, 1901, 1902, 1905]), (0x1000000000, [1889, 1890, 1898, 1899, 1902, 1903]), (0x40000000000040000100000000000000040000040000010001000, [1889, 1890, 1898, 1901, 1906]), (0x40000001000000000000000000000000000000001010040040000001, [1889, 1890, 1898, 1906]), (0x40000000000000000000000, [1889, 1890, 1900, 1901, 1902, 1903]), (0x40000000000000000000000000000000000000, [1889, 1890, 1903, 1906, 1907]), (0x40000000000000000000000000000000000, [1889, 1896, 1897, 1898, 1901]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1889, 1896, 1897, 1898, 1905]), (0x1000000000000000000000000000000000040040, [1889, 1896, 1897, 1899]), (0x1001000000000001000000000000000000000000000000, [1889, 1896, 1898, 1900, 1901, 1902]), (0x6000000026bffbffbebfeffefbeebfebfffeffefbffbffbeffefaffbefaffbefbe, [1889, 1899, 1901, 1902, 1906])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs12 :
    Inputs 5443200000 840 217 1080000 400328 0 1 need12 base12 gridL12 gridH12 panels12 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows12 : panels12.ok gridL12.out gridH12.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected12 : Needed14_12 :=
  bands doneL12 doneH12 inputs12 rows12
    (xs := needed14_12) (by decide +kernel)

end SunCheck14
end

-- LocalK14R013
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need13 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 1, 256, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base13 : Fin 14 → ℕ := ![143, 41580, 17820, 2700, 1, 540, 1, 34560, 18900, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels13 : Panels := ⟨1, 540, 941220, [], subDigits 0x4 16356 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffff64064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x9bf9bffffc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ff, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1760, 1761, 1762, 1763, 1764, 1766, 1767]), (0x800, [1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs13 :
    Inputs 5443200000 840 97 1080000 723796 0 1 need13 base13 gridL13 gridH13 panels13 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows13 : panels13.ok gridL13.out gridH13.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected13 : Needed14_13 :=
  bands doneL13 doneH13 inputs13 rows13
    (xs := needed14_13) (by decide +kernel)

end SunCheck14
end

-- LocalK14R014
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need14 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 256, 1, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base14 : Fin 14 → ℕ := ![143, 41580, 17820, 2700, 1, 540, 34560, 1, 18900, 1, 1, 17820, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels14 : Panels := ⟨1, 540, 941220, [], subDigits 0xffffffffffffffffffffffffffffffe07ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000004 16536 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefa7f, [1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766]), (0x10580, [1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs14 :
    Inputs 5443200000 840 202 1080000 689237 0 1 need14 base14 gridL14 gridH14 panels14 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows14 : panels14.ok gridL14.out gridH14.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected14 : Needed14_14 :=
  bands doneL14 doneH14 inputs14 rows14
    (xs := needed14_14) (by decide +kernel)

end SunCheck14
end

open SunRows SunBands SunCheck14
theorem orient {a b d : ℕ} (h : Run 14 5443200000 (5443200000/d) a b)
    (dv : 5443200000/d ∣ 5443200000) :
    ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → Hit 14 5443200000 z := by
  intro x lo hi z e
  rcases e with e|e
  · exact h x lo hi z e
  · exact (h x lo hi).reflect (by decide) dv e z (Nat.ModEq.refl _)
theorem item1_0 : Run 14 5443200000 (5443200000/6) 393616471 400262551 :=
  selected1 (needed14_1[0]) (List.getElem_mem _)
theorem item2_0 : Run 14 5443200000 (5443200000/6) 132594549 142815669 :=
  selected2 (needed14_2[0]) (List.getElem_mem _)
theorem item3_0 : Run 14 5443200000 (5443200000/6) 245984470 256205590 :=
  selected3 (needed14_3[0]) (List.getElem_mem _)
theorem item4_0 : Run 14 5443200000 (5443200000/6) 116519976 126559016 :=
  selected4 (needed14_4[0]) (List.getElem_mem _)
theorem item5_0 : Run 14 5443200000 (5443200000/6) 30365681 37857101 :=
  selected5 (needed14_5[0]) (List.getElem_mem _)
theorem item5_1 : Run 14 5443200000 (5443200000/6) 30175061 30230681 :=
  selected5 (needed14_5[1]) (List.getElem_mem _)
theorem item5_2 : Run 14 5443200000 (5443200000/6) 30269561 30313841 :=
  selected5 (needed14_5[2]) (List.getElem_mem _)
theorem item5_3 : Run 14 5443200000 (5443200000/6) 30326261 30365141 :=
  selected5 (needed14_5[3]) (List.getElem_mem _)
theorem item5_4 : Run 14 5443200000 (5443200000/6) 30242561 30268481 :=
  selected5 (needed14_5[4]) (List.getElem_mem _)
theorem item6_0 : Run 14 5443200000 (5443200000/6) 143858562 151222542 :=
  selected6 (needed14_6[0]) (List.getElem_mem _)
theorem item7_0 : Run 14 5443200000 (5443200000/6) 288619053 296133153 :=
  selected7 (needed14_7[0]) (List.getElem_mem _)
theorem item8_0 : Run 14 5443200000 (5443200000/6) 401795494 409486174 :=
  selected8 (needed14_8[0]) (List.getElem_mem _)
theorem item9_0 : Run 14 5443200000 (5443200000/6) 350743161 358157901 :=
  selected9 (needed14_9[0]) (List.getElem_mem _)
theorem item10_0 : Run 14 5443200000 (5443200000/6) 262227819 272398539 :=
  selected10 (needed14_10[0]) (List.getElem_mem _)
theorem item11_0 : Run 14 5443200000 (5443200000/6) 375648652 385822732 :=
  selected11 (needed14_11[0]) (List.getElem_mem _)
theorem item12_0 : Run 14 5443200000 (5443200000/6) 236113568 246576608 :=
  selected12 (needed14_12[0]) (List.getElem_mem _)
theorem item13_0 : Run 14 5443200000 (5443200000/6) 106852696 114317116 :=
  selected13 (needed14_13[0]) (List.getElem_mem _)
theorem item14_0 : Run 14 5443200000 (5443200000/6) 220218137 227779757 :=
  selected14 (needed14_14[0]) (List.getElem_mem _)
theorem item14_1 : Run 14 5443200000 (5443200000/6) 227828357 227933657 :=
  selected14 (needed14_14[1]) (List.getElem_mem _)
theorem item14_2 : Run 14 5443200000 (5443200000/6) 227936897 228003317 :=
  selected14 (needed14_14[2]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  exact ⟨⟨⟨⟨orient (d := 6) item1_0 (by decide),orient (d := 6) item2_0 (by decide)⟩,⟨orient (d := 6) item3_0 (by decide),⟨orient (d := 6) item4_0 (by decide),orient (d := 6) item5_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item5_1 (by decide),orient (d := 6) item5_2 (by decide)⟩,⟨orient (d := 6) item5_3 (by decide),⟨orient (d := 6) item5_4 (by decide),orient (d := 6) item6_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item7_0 (by decide),orient (d := 6) item8_0 (by decide)⟩,⟨orient (d := 6) item9_0 (by decide),⟨orient (d := 6) item10_0 (by decide),orient (d := 6) item11_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item12_0 (by decide),orient (d := 6) item13_0 (by decide)⟩,⟨orient (d := 6) item14_0 (by decide),⟨orient (d := 6) item14_1 (by decide),orient (d := 6) item14_2 (by decide)⟩⟩⟩⟩⟩
