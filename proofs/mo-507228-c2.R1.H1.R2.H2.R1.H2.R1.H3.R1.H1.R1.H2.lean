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

def needed14_15 : List (ℕ × ℕ) := [(4056061,12420121)]

def Needed14_15 : Prop := Band 14 5443200000 840 82 1080000 needed14_15

def needed14_16 : List (ℕ × ℕ) := [(6391757,12523457)]

def Needed14_16 : Prop := Band 14 5443200000 840 145 1080000 needed14_16

def needed14_17 : List (ℕ × ℕ) := [(6153078,12485658)]

def Needed14_17 : Prop := Band 14 5443200000 840 250 1080000 needed14_17

def needed14_19 : List (ℕ × ℕ) := [(2682334,12672874)]

def Needed14_19 : Prop := Band 14 5443200000 840 76 1080000 needed14_19

def needed14_20 : List (ℕ × ℕ) := [(2166502,10040782)]

def Needed14_20 : Prop := Band 14 5443200000 840 247 1080000 needed14_20

def needed14_21 : List (ℕ × ℕ) := [(4635541,9992981)]

def Needed14_21 : Prop := Band 14 5443200000 840 196 1080000 needed14_21

def needed14_22 : List (ℕ × ℕ) := [(4605096,9961896)]

def Needed14_22 : Prop := Band 14 5443200000 840 316 1080000 needed14_22

def needed14_23 : List (ℕ × ℕ) := [(1229591,5727791)]

def Needed14_23 : Prop := Band 14 5443200000 840 412 1080000 needed14_23

def needed14_24 : List (ℕ × ℕ) := [(1812397,12096697)]

def Needed14_24 : Prop := Band 14 5443200000 840 31 1080000 needed14_24

def needed14_25 : List (ℕ × ℕ) := [(2603449,10097569)]

def Needed14_25 : Prop := Band 14 5443200000 840 289 1080000 needed14_25

def needed14_26 : List (ℕ × ℕ) := [(3040951,9905971)]

def Needed14_26 : Prop := Band 14 5443200000 840 169 1080000 needed14_26

def needed14_27 : List (ℕ × ℕ) := [(2268145,9849745)]

def Needed14_27 : Prop := Band 14 5443200000 840 58 1080000 needed14_27

def needed14_28 : List (ℕ × ℕ) := [(2285129,11927369)]

def Needed14_28 : Prop := Band 14 5443200000 840 49 1080000 needed14_28

def needed14_29 : List (ℕ × ℕ) := [(3217731,10547151)]

def Needed14_29 : Prop := Band 14 5443200000 840 337 1080000 needed14_29

def needed14_30 : List (ℕ × ℕ) := [(2694878,11146078)]

def Needed14_30 : Prop := Band 14 5443200000 840 178 1080000 needed14_30

def needed14_31 : List (ℕ × ℕ) := [(1591225,12185485)]

def Needed14_31 : Prop := Band 14 5443200000 840 385 1080000 needed14_31

def needed14_32 : List (ℕ × ℕ) := [(3029669,11416869)]

def Needed14_32 : Prop := Band 14 5443200000 840 193 1080000 needed14_32

def needed14_33 : List (ℕ × ℕ) := [(7550913,11647893)]

def Needed14_33 : Prop := Band 14 5443200000 840 394 1080000 needed14_33

def needed14_34 : List (ℕ × ℕ) := [(2394145,11896525)]

def Needed14_34 : Prop := Band 14 5443200000 840 154 1080000 needed14_34

def needed14_36 : List (ℕ × ℕ) := [(2829635,12438935)]

def Needed14_36 : Prop := Band 14 5443200000 840 73 1080000 needed14_36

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
def gridL21 : Grid := ⟨13, 1231, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(0, (.dup 1001 .one)), (2, (.dup 891 .one)), (11, (.dup 891 .one)), (13, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (6, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 59 (.both (.dup 8 (.add 37 .one)) (.both (.dup 18 (.add 87 .one)) (.dup 65 .one))))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 18 (.both (.dup 11 (.add 20 .one)) (.both (.dup 55 .one) (.add 110 .one))))))) (.both (.dup 26 (.dup 63 .one)) (.add 4 (.both (.dup 49 (.dup 121 .one)) (.add 139 .one)))))) (.add 188 (.both (.both (.dup 360 (.add 11 (.both (.dup 24 (.add 16 (.dup 264 .one))) (.both (.dup 90 (.add 70 (.dup 180 .one))) (.both (.dup 8 (.add 80 .one)) (.dup 115 .one)))))) (.both (.dup 96 (.add 35 (.both (.dup 12 (.add 100 .one)) (.both (.dup 128 (.add 448 .one)) .one)))) (.both (.dup 15 (.add 21 (.dup 735 .one))) (.both (.dup 48 (.add 63 (.dup 148 .one))) (.both (.dup 189 (.dup 378 .one)) (.add 3 (.both (.dup 21 (.add 192 .one)) (.both (.dup 64 .one) (.add 158 (.both (.dup 175 .one) (.add 350 .one))))))))))) (.add 819 (.both (.dup 14 (.add 112 .one)) (.both (.dup 30 (.add 42 .one)) (.both (.dup 48 (.add 144 .one)) .one)))))))), (10, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 3 (.add 7 .one)) (.both (.dup 8 (.add 22 .one)) .one))))) (.add 8 (.both (.dup 3 (.add 12 (.dup 11 .one))) (.both (.dup 6 .one) (.add 27 (.dup 9 .one)))))) (.add 53 (.both (.dup 12 (.add 6 (.both (.dup 40 (.dup 68 .one)) (.add 3 (.both (.dup 21 .one) (.add 45 (.dup 42 .one))))))) (.both (.dup 16 (.both (.dup 10 .one) (.add 90 .one))) (.add 2 (.both (.dup 9 (.add 25 (.dup 45 .one))) (.both (.dup 3 (.add 133 .one)) (.both (.dup 49 .one) (.add 119 .one))))))))) (.add 199 (.both (.both (.dup 24 (.both (.dup 16 .one) (.add 56 (.both (.dup 36 (.add 44 .one)) (.dup 224 .one))))) (.add 10 (.both (.dup 27 (.add 15 (.both (.dup 18 .one) (.add 63 (.dup 90 .one))))) (.both (.dup 16 (.add 174 (.dup 48 .one))) (.both (.dup 30 (.add 110 (.dup 100 .one))) (.dup 276 .one)))))) (.add 312 (.both (.dup 72 (.add 64 (.both (.dup 24 .one) (.add 192 (.both (.dup 132 .one) (.add 312 .one)))))) (.both (.dup 160 (.add 28 (.both (.dup 20 .one) (.add 100 (.dup 320 .one))))) (.both (.dup 81 (.add 163 (.both (.dup 189 .one) (.add 459 .one)))) (.both (.dup 13 .one) (.add 55 (.both (.dup 63 .one) (.add 243 (.both (.dup 86 .one) (.add 390 .one))))))))))))))], addDigits 0x40018000000000020004800000208010040008210040048000100a0080000400000202814405020030002800ca5abe2fea7a9baaba2f5ee2a2a6888b37b3bbab92f9927462762a050213409093016090116412196030c900b4080082110422006096300490072210692080090b207a0ba7c90936032ab809008203bd00000010000000000000000800000000000000000000400000000000000000000010010004000000000000000010000000000001000000000008010000010000101184000010000000000000000004000020000000000000000000000000000080000005000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000005000000000000000000000000000000000000000000082000940002000084000001040400000200000004000400080004000001000000001000000000224a05100148020340140a0410810737084004054010624d30414c160a5c0a5064184100140138812804205070005a4404434c0d09408483100c05c8004544ac4a0800130400202c15507020035016808db5fbeefeb7fdfebbeaf5ff6f7efbc8f7fffbbabfef99b7cebff3e9f5a3fdaf9bfefeefebbec77fd7fbcfff8fffb5bffbb8f3fee6bf7b7ceffbfea7ffbebb5af6f7e7aafbfed7d3ebbfabdffcbbe93fd00000010000000004010000800002000000004000000400094001000000400000018010044000000000000000014054100209004000001200000050410010214101184000014808110044000216084008082040040009080200040200000808000000028104010202000380c0000408000004000002000000010400004000081000022002010110040072200200000000200000280c000200000108000000000000000000000400000000000100000000000000000000000010000000020000040001008001000000400000000000100040000010000000000000100040000000000004000100000000000000020000020004100000020040000a0054410026080040000010201010000c030b1e10002000010008013088099010004000082004000401084080c100148108004100800800000200000624000010044900068805b5c8a2d2a4e09089a8d1f1400ab180978900a82ca198008086a06880a3c0831aa0128d28a4c370842899838ca683806890b09080be700ca9428401d4ba081280c4a3889070d199a2af88909029201708000000001800010401020018010001000000100000000021000410021800400040000000000000000420000000000000000000480000000000000000001400000808000000080000000400000480000000110000000820004000020000c00044000400848800008020000800008880008c088402a008004000c009008a04028a20200000020a0800280080802880002000a002400000008088020200c080080002000000000000000000000000000000001000000000004000000000000000000000400000000000000000000000000000000220008020400000002100000000000400000000000000000000000800000000000000000040000000004000200000000000000000000000020000000080000000400020000000000000000001040404400000000500000500000001010500100004000044000000400c0004008108400000480001000800002400000000800000000042482080000000800010060000002000804400600006002400c1404100d09030140004400000100024160144004104000000004500000021000400001040005046041641080005440040400073441050427501700001090401108144481646c0008d49d0404c441816270227484401048c4004333004004405044600400441800e40050024464c0410003250041405401446101400040184045600440544404066485019c84482400302601000021008000020002130001011400200300000000004d000000422004100000050116000000000900020004010402040020c01101040301620110010140100048000020000800008100024004264104220608108061210044220221124101008800264820060328108066800224000100408058220008a4000012002c1000000000100030000200220082220000000222200020200200000000031003020010300200110020212020200000220200000000000000000000000000000826930122024020200005a00020560804120500834012800432100000a008001421e68100c43411c25003e400594484404106005895012430080480115405140010001c103220b01020000004000000040000201001000040002000001080050004002100008000340040040000110b481500400c001044000800000985d14582906d008600258300410220a1008b0084002802c100c2000083286b808d2092040091400c031020167404408407a060018204000021c2808104800000418ca901800203688100082009a8c0812000400808c0480a48080080c0c2190802103800008898881080480010822810a2288082000002a00080988 724 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL22 : Grid := ⟨13, 1231, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1049, 1133, 1151, 1199, 1214]), [(13, (.dup 1001 .one)), (2, (.dup 891 .one)), (11, (.dup 891 .one)), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (7, (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 44 (.add 2 (.both (.dup 24 .one) (.add 84 .one)))) (.both (.dup 18 .one) (.add 40 (.dup 58 .one))))))) (.add 8 (.both (.dup 6 (.both (.dup 11 (.add 55 .one)) (.both (.dup 33 .one) (.add 111 (.dup 42 .one))))) (.add 9 (.both (.dup 45 (.both (.dup 9 .one) (.add 27 (.dup 60 .one)))) (.add 12 (.both (.dup 5 .one) (.add 98 (.both (.dup 7 .one) (.add 32 .one)))))))))) (.add 174 (.both (.dup 120 (.add 5 (.both (.dup 240 (.both (.dup 60 .one) (.add 540 .one))) (.add 20 (.both (.dup 16 .one) (.add 80 (.both (.dup 125 .one) (.add 368 .one)))))))) (.both (.dup 64 (.add 17 (.both (.dup 32 .one) (.add 192 (.both (.dup 192 .one) (.add 416 .one)))))) (.both (.dup 378 (.add 14 (.both (.dup 54 (.add 189 .one)) (.both (.dup 63 .one) (.add 483 .one))))) (.both (.dup 140 (.both (.dup 35 .one) (.add 385 .one))) (.add 50 (.both (.dup 45 (.dup 675 .one)) (.add 99 (.both (.dup 126 .one) (.add 351 (.both (.dup 221 .one) (.add 477 .one)))))))))))))), (10, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.both (.dup 10 (.add 30 .one)) .one))))) (.add 7 (.both (.dup 4 (.add 8 (.dup 20 .one))) (.dup 6 .one)))) (.add 47 (.both (.dup 6 (.both (.dup 2 .one) (.add 16 (.both (.dup 9 (.add 11 .one)) (.both (.dup 18 (.add 80 .one)) (.dup 56 .one)))))) (.add 12 (.both (.dup 12 (.both (.dup 4 (.add 36 .one)) (.dup 68 .one))) (.add 3 (.both (.dup 25 (.add 17 (.dup 55 .one))) .one))))))) (.add 174 (.both (.both (.dup 36 (.add 5 (.both (.dup 9 .one) (.add 72 (.both (.dup 24 (.add 48 .one)) (.dup 132 .one)))))) (.both (.dup 80 (.add 25 (.both (.dup 30 (.add 40 .one)) .one))) (.both (.dup 32 (.add 17 (.dup 208 .one))) (.both (.dup 13 (.add 68 .one)) (.both (.dup 27 (.add 203 .one)) (.both (.dup 35 .one) (.add 140 .one))))))) (.add 273 (.both (.dup 144 (.add 38 (.both (.dup 18 .one) (.add 90 (.both (.dup 108 (.add 180 .one)) .one))))) (.both (.dup 150 (.add 2 (.both (.dup 75 .one) (.add 360 .one)))) (.both (.dup 32 (.dup 320 .one)) (.add 64 (.both (.dup 7 (.add 48 .one)) (.both (.dup 49 (.add 384 .one)) (.both (.dup 60 (.add 128 .one)) (.both (.dup 210 (.add 328 .one)) .one)))))))))))))], addDigits 0x80008000000000000000000000108080008100200000000100800040000008000080200000011000000000000000000000000000000004000000000800000000000000000000000000000000000000000082800008000000000800000000001000808000000000000001000000081040002000000000080040800020004080000100124000000000028128000020020000020000020000000000000000000000000000000000000000000000000008008000808008000000000000000008000000000000000000000000000000000000000000000000000000000000000a000200002000000000002000012200000000000000000400110080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000040000004000000000000000000000000000000000000000000000004000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000002000200000000000000000080080000000000000000000000000000040000000000000000040000000000000000000200000000008000001004000220000000400000000040200000000200000000000000000000000000000000000000002000220200000008800242802008000000c02808000000020240800004800220a50e00208062010820a202200a02220026281402220006002000282000182a02200080020800300000221800208028808028800800008020208820080802020224000022924800000000000022160084422040830c0082400450040000102010100020000420400408a850526660043044800800000000000020000000000010000000000000000004 10048 0x400000000120404020260026125050400004440000001060000040004041004410001020410000420010100021105100100000000000100020000020000000000000000000000000000200000000000000000000000000000200000000000000000000000000000000000000002000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200020000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000400000000004200000080200000000020000000000000000000a00000080000000400000000002080000000040000080004000000002040000000005001003400080248042080008008000041008d090001010400010400000000000000000000402000000040010280000400c0a00100021008000000000880100008008120848918001041081c6318913b040295081151088141050d5149c0210a14725000514456810d180153859300000000000000000000000000000000000000000080000000000008000002000040000000000000000000000000800000400200000000800000000000000000002000000000000000000008002000604d4470d03d4106091c4078d1299600115751c401556e114161104643c0553450010641001650402000404080402000000000000000000000000000900000000104000020000004100000008802000800822000000000288080110000000000220022020800108000020000900020820882c00448000128164304a22820c110a40e0078d1683402aa206a2c28c202860e8850c3098d1d8823012480019c0842080080000a809000c0028a02004021a206088c00c0a021403218080800020a088470092290c9a096c918201045161e4f59f1bb842e95cbf551cd91d3451ddd79e0138b3cf072a053cc7e934d7621d5a59b00080000c08409a0000002020800200e0000202002202008800001000488002802000002000100002202802800000000000400000a8008040000009240000211044000000000001080009080000018007d57fdf7ff4fd71f5d647fffb7d67dd5f751f5175d4e5f49657577c7bddd755b6d3ed92536d66330a55d4f94c1a2200100040910000100000000009020002021e444008202020010004820808002480022218b20400c9910001000021a0800200022321800904200024121103020c029ea289c2b008e2216610ea20ea8c3b0a70e047bd16a352eaeb67eacbae2aea63fbc74c38f8dd588b1812c9289988a5a0412818a0900389074829a0028d2699a88288c18f0aaa1e23a9829289872824aa438c1b2fbc9a6bcd99d2c9a4b1e9ccf5af1fb8e7e9d4af7d55db5db453ddd79d0d3abbcd172f0dbcefed35f76a1d5f5db10080001008008240001002804400908000008200a00008000600038000000000240000800000000848208008000000000440040000026008630880040ac0200500480010290a88200008000008000487fd7fdf7ffcff7bfdd65ffdf37d66d5fd759fd375f4eb7c965967767f1dd75530d96d16536534920a6db6db2492000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL28 : Grid := ⟨13, 1380, 0, (3, [0, 1, 2, 3, 4, 6, 8, 11, 13, 14, 17, 19, 20, 24, 26, 27, 34, 39, 41, 44, 47, 49, 55, 63, 69, 71, 74, 79, 80, 99, 104, 111, 119, 127, 134, 143, 149, 159, 161, 174, 188, 191, 199, 215, 223, 224, 239, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 479, 485, 503, 511, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295]), [(0, (.dup 1001 .one)), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (4, (.both (.both (.dup 8 (.both (.dup 4 (.add 1 (.dup 18 .one))) (.both (.dup 7 .one) (.add 26 (.both (.dup 13 .one) (.add 93 (.dup 40 .one))))))) (.add 2 (.both (.dup 54 (.add 78 (.both (.dup 81 (.dup 108 .one)) (.add 45 (.both (.dup 234 (.add 450 .one)) .one))))) (.both (.dup 192 (.add 61 (.both (.dup 128 (.dup 256 .one)) (.add 416 .one)))) (.both (.dup 15 (.both (.dup 18 .one) (.add 402 .one))) (.add 1 (.both (.dup 10 (.add 1 (.dup 65 .one))) (.both (.dup 21 (.add 38 (.dup 42 .one))) (.both (.dup 20 (.add 536 .one)) (.both (.dup 41 .one) (.add 311 (.both (.dup 48 (.add 405 .one)) .one)))))))))))) (.add 944 (.both (.both (.dup 16 (.add 63 .one)) (.dup 27 .one)) (.add 135 (.both (.dup 54 .one) (.add 135 (.dup 65 .one)))))))), (9, (.both (.both (.both (.dup 6 (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.dup 12 .one)))) (.add 4 (.dup 11 .one))) (.add 26 (.both (.dup 3 (.both (.dup 5 .one) (.add 15 (.both (.dup 18 .one) (.add 39 .one))))) (.add 1 (.both (.dup 16 (.add 12 (.both (.dup 6 (.add 8 .one)) .one))) (.dup 52 .one)))))) (.add 89 (.both (.both (.dup 18 (.both (.dup 30 (.add 72 .one)) (.dup 36 .one))) (.add 6 (.both (.dup 7 (.add 9 (.dup 23 .one))) (.both (.dup 8 (.add 64 (.dup 56 .one))) (.dup 44 .one))))) (.add 150 (.both (.dup 80 (.both (.dup 16 .one) (.add 40 .one))) (.add 12 (.both (.dup 81 (.add 72 (.dup 162 .one))) (.both (.dup 18 .one) (.add 132 (.both (.dup 28 (.add 36 .one)) (.both (.dup 56 (.add 456 .one)) (.both (.dup 128 .one) (.add 256 .one)))))))))))))), (10, (.both (.both (.both (.dup 2 (.both (.dup 1 (.dup 4 .one)) (.add 11 .one))) (.add 8 (.dup 7 .one))) (.add 20 (.both (.dup 1 (.add 6 (.dup 8 .one))) (.both (.dup 4 .one) (.add 11 .one))))) (.add 39 (.both (.both (.dup 2 (.both (.dup 14 .one) (.add 30 .one))) (.add 8 (.both (.dup 15 (.both (.dup 6 (.add 27 .one)) .one)) (.add 32 (.dup 4 .one))))) (.add 68 (.both (.dup 4 .one) (.add 12 (.both (.dup 6 .one) (.add 15 .one)))))))))], subDigits 0x219e8 17640 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffff7ffffffff7ffde6980000002080000000000010000000080000000080000000000002000080000000802000080082000082080002000000000080000000000002000000800000000800219e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdf7fffffffffffeffffffff7ffffffff7ffffffffffffdffff7ffcffff60d00c20e3080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000020800000000000100000000800000000800000000000020000800300009f2ff3df1cf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH19 : Grid := ⟨12, 1672, 0, (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 559, 639, 895, 1119, 1279]), [(12, (.both (.dup 858 (.both (.dup 286 (.dup 143 .one)) (.add 715 .one))) (.add 572 .one))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (10, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (7, (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.both (.dup 112 .one) (.add 448 .one))))), (0, (.both (.both (.dup 231 (.both (.dup 77 .one) (.add 154 .one))) (.add 539 .one)) (.add 616 (.both (.dup 462 (.both (.dup 77 .one) (.add 231 .one))) (.add 847 .one))))), (8, (.both (.both (.dup 2 (.both (.dup 1 (.dup 5 .one)) (.add 11 (.dup 4 .one)))) (.add 20 (.both (.dup 8 (.add 3 (.both (.dup 4 .one) (.add 24 .one)))) (.both (.dup 21 .one) (.add 42 .one))))) (.add 63 (.both (.both (.dup 16 (.add 32 (.dup 32 .one))) (.both (.dup 8 .one) (.add 20 (.both (.dup 24 (.add 84 .one)) (.dup 42 .one))))) (.add 160 (.both (.dup 128 (.add 32 (.both (.dup 192 .one) (.add 512 .one)))) (.both (.dup 28 .one) (.add 64 (.both (.dup 48 .one) (.add 216 .one))))))))))], subDigits 0x202048a90342000302098008040220200866824e24a8584028520864b44c40220e40c2008ad0a6cd8e20008c60a0a581ce8a28546081c8682e4c6160078a17045a94e89545c9dccbe3c606838a3d4ae1230e29c9380288a206b9c1a62a53a0b2cca8e3bdae9765b07220c1d2eaa9ef57e1d98feae8e79ecdc3f00b0e8dff47ed9c5fa7ff7d7fecd7ff6f8efffd4f1e6b6f53eeb15ff6fbffcb7775fdb5fbf43fffdf9effd7fdefa5db6b7ef7bf6bb2ffffdebfffef77fd7ffffbdf7befff7fed77ff7edefbfdafdffffffefefffe7ff7fffd7fffeffeffbfff7affff5f7bfbfeff7fffffdefffffefff7fffffffcfdffffff7ffffffffffffef7fffbf7ebff7fffff77ffefdffffefffffbfbfffedffffeffffffffffffffffeffffff6ff5fff7fffffffffffffefffffffbffffffffffffffff7f7fffffebffffeffffffffffefffffffffffffffffffffffffffffffeffffffffffff7fffefffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffeffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 14104 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000080020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000080000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000800000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000000000000000008020000000000000800000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000010000000000000000000000000804000000008800000000000000000120008000000000000000000000800000080002000020008000000000000000800000000008000480000000000000000000000004000000800088000000000000000000000000000000000000000000000000000100000000000000000000000280100800000000000000000000000000200000002008006000000000080400000000400000000000000880004080100200080020000080000800000000080000000000800088400008800020800000000000080020000000000000020000102000200004000000480880000000010000020100000800002100000000000240046000004400004000002000830004000020142002090020080c04420808e2000008000400201040010280408800001000002a3684c20208200200121084001008020100000004800229020a40070224849002228100100807000a09169001020948021001002060b20008801842cc6085a2861080120b248a8e204ae4aad52c00010c00808426c382ba0a09a099680010ac8a8004848049aa420080902391602a114400b02223508121941810a06b01a261d8148158b41a4f920282a0842e3850ea20803e3418ee266e4c35b633a04a6d8ed621be8d30eb581b3f18d9398b3df6586a120369e4916bb43b30b6dbaa8082290a681b1ab039abf7cdb8e7ee8e9a76f99bbdf8dcfb267fa8173e3eebbeadebaff6ffbffeec9f2632bb2337afe3bd8cbf9e902bd7a3e9fed9727edbb5f70f1f54619f83765efffe7cff77cffd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH20 : Grid := ⟨10, 1665, 2, (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), [(10, (.both (.dup 231 (.both (.dup 77 .one) (.add 154 .one))) (.add 539 (.both (.dup 462 (.add 77 (.both (.dup 77 .one) (.add 231 .one)))) .one)))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (9, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (3, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one)))), (6, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one))) (.add 1115 (.dup 160 .one)))), (1, (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 15 .one) (.add 35 (.dup 20 .one))))) (.add 175 (.both (.both (.dup 40 (.add 60 (.dup 80 .one))) (.both (.dup 30 .one) (.add 135 (.dup 105 .one)))) (.add 300 (.both (.dup 160 (.both (.dup 80 .one) (.add 480 .one))) (.add 150 (.both (.dup 210 .one) (.add 630 .one)))))))))], addDigits 0x2829b148361a1eb1c15c2dca1135c3ed12c0baf6b345b40b4be25e543f4a876e1accb63d5023dcc73583cbec50580de26b6a794b719bab28d873547c29a018ae3057b5e9a96b08da98c8f05d6e9a81a695281546d936d3a9bd7b43c1bcf43de9cd029275b8354c6ef54bf6dfeeef761b85837b2ef687f4b0a33db263a5ee5da2fa3d3f535ebfb2793edbaab5ef592dc6453eebef06537de7f36978cb6ab71eed6dd3996efb2df5fd3f979dccb59b47aa4ae8b1ef6feefbfbf817cf299a437f5cbdbcbaeb67fefb6fbe6b7c3e9ec5f97beeb7aba76ee9af0a1db6dab1b98bc3b5f6f569dbf97ed6356cbd7eb6f6cfb6dbceaffecbc7db793bff63e6b98b24bafba7fe7da4fafe37976dacbb793f93edfdfb5fad9e73aefeed3bd73af683f8fdfaffa3efedefd37b7673a5fcfd3ba2ffeeb79f4beaf3ceedb3b9fef9fbd0fb7d6dbe67f6defda5bbffbfd6ffdfaefa7e9fdeedfb7c8f92f7b0b2efffff7bf6caabbdfedbffc7ef8adee94dbdbdbcbd5cb6b75bb59fbfef5fdba7d7e9777f69fdbe8fffda6ff5fbfd677adf3f916fff2dfd2efafffdf7ff6ffe263ffeee3eff797ebbcb7cdedbfdfff77fdbfd7a7f7ff0bffbf7dbffb78e6ff7fec9a3efb9ef9ffbf5bdedfffff3fff271fefecffed67fefb96bfd9efee6bbffcfaf57aef7ebefff7bfebbebfd8edbfff7fbbefbedf6bfbdffff5fbeffffb7ff1fefff0fefc7fb67ffebf4baefbdff7ffdeafdefffffb7d67fffbbbd3ff2fdfffeffeff3ef6df6af7eff7bfeffeffd9fffaffefbe8fbfbebfbedf7ffffee9fefbfffedeffb6fff97b9efdffbfffb6efffbfff6fef5eedfcfbed67fbfbdff7fbffda7ff7dffd3eb3ebfedb7fffff7e3ebfdfedbffffffefbbfffafffffffffeffbfebb7ff7f77fbebf3f7efaffffffde9cffdbf7ff7fafd7ffffdbfdf7fffb9dfffbf7fedffff67f7ffadf7e9fffff9f6dbefbcffddffffffeffbffebfffffeffffbeffffbfffcfffffcff7f7bfaebbfbbfff6ffffbfff7f6fd7fffffffdf7fffbf7f7ffff7ffbfefffff7fbeffadffff7bfffbfbfefafffffeffbdfbfbffffffffbfff3ffb3fb5bf7feffbffeff7fffffffffdbeeff5bff9f7f2fdfeffdfbede7dffff7fffff7feffffffff7ffefffeb5fffbffdffeffedf4fbdffe7edfbffff9ffdffbffdfdffdfb7ff4ffffa5ffff3ffebfb7bffb76ffffbffe7fffffefaefffdefdffbf7fffffbfbfbfffbf6f7fbff7ffbffbfbf7fffbfdff79fefe7ffdfbfebfffeffdffeffeffdeb5ff7de7fbeffff7effffffffffffdbfbeeff7fafdffffffffffff3fffffffbffde79febefdfffefffeffffffbf6bbfffeff7ffffebffcfbfeeff3fdffbffffef7fbbefbffffffefbfffffffff7fbfffebffeffff7fcffffbfff7eddfdbfbfffffbfdfafbf7ffffeffbefffdfffffbffffebfeff5ffefef7fcbbefffbfcfffbfffbebfffedfff9ffffffb7f7ffeff7fff7bff9ffeffdf7fafdffffff7eff7d7fbffb3effffffbf7fefebffffffefffff7bf4dbefeeff7dfeffb7fffaffffbffdffbffffebeffbffffffffbefeff7ffbfdfffbfffeffffbffb7ffffffffff7fdffdffbfffefff5ffffffffdfffdbff7fdbfdffbf7ffffffff7bfeffffa5faffbfbfeffffffffeffdbffbffdffffcfaff76bffffdffff7efffffebb7defffefafdfeffff3ffd4fbfbfdef7bffdefe7ffffffebffdffff7bfffffff7ffffefffdffff77b3ffbedfefbeffdff7ffbbefffefaffbff7ffffffff7efbf7dfffdfcfdf7fb7fbf9ffff7dbefbfffdfffbf7feed6ffaffe7fffdffbfefbffffff7bfffaf7effbebfffbadffff7f76bbdfbdfb7fefff7fbff37dfffffbfff7fff1bffff7fefff6bbfffedfff7fff7f3fbfceefbf7feefefdffffeffdffebf7fffffdfb7dfffefdfffbfffebeffffffebfefbdffefffffffaf7eff7ff3ffffbffb7effdfbdfb7fffffffbfdfed6ffffffef3fffd7fddfdfdfd6fffff7fd7bdffbf7ff6bfffaedf7ffffadfbfff7feaf77bffffeffdfbcffffafdadfbef3fdfff7fbf5b7efffffdff7beede7f3effeffdd7f3f6bbfdfddffb7ffeffbfdf7e0ff7f5ffb359ffbbcffdff5defffffefffebfeffebffbfefa5fffffefb7dbcf8ff3ff26dffbbf97ebbdfefff7b7fffffbdf7ef37d7fbf7bbefb7db5f6dffe5fddbde3ff37dfe3f7df7dfdff7df6bfd7e5fbff76fee7fffffffeb7ffaf3f6fe7da9dacf5ad6fdffbb7b0edf9bddff7dedea6ba7f7e73e77f9bfffeffddbc3f5fce57efffd77f3fc3eb74e6fff5bbc7f5fef6eddeff16b8fde8dfdbfe7359a7ff5fedda7fa7f5ed1febeb8eb26738f859b79ecdecf27f6eb7d563ff691efbdebcbf5fcfdfd5bdfe0b36df73b6e979dd59d9b0feed2cfadb66f2b9ad313f7abb9b1fef5aa4d22488b35da6d3eb95c6effccc5432bed725aaf86e9cdd60976b8bbfd8acbb5feed67dbca5e967465b04c36b5c194571d8b8e748f514d2fc2f353146b6098e8853e4d77fa533e9a5d3c99a976939d8dbb1a3cd0f017b6290fdab2a292e0bd0a11f43c8dc5634f6a628d63342f82ab47bc8108c4534da1c12d085b11c1c4418180c08 2420 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL32 : Grid := ⟨13, 1185, 0, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 377, 383, 399, 404, 419, 431, 447, 449, 479, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 755, 767, 799, 863, 895, 899, 1007, 1079, 1133, 1151]), [(11, (.dup 891 .one)), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (13, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (4, (.both (.dup 24 (.add 2 (.both (.dup 4 (.add 1 (.both (.dup 8 .one) (.add 52 .one)))) (.both (.dup 144 (.add 21 (.both (.dup 48 .one) (.add 312 .one)))) (.both (.dup 3 (.dup 15 .one)) (.add 78 (.both (.dup 39 .one) (.add 175 .one)))))))) (.both (.both (.dup 9 (.both (.dup 4 .one) (.add 53 (.both (.dup 54 (.add 72 .one)) (.dup 189 .one))))) (.add 1 (.both (.dup 20 (.add 13 (.both (.dup 32 (.add 93 .one)) (.dup 55 .one)))) (.both (.dup 48 (.add 62 (.dup 98 .one))) (.both (.dup 2 (.add 5 .one)) (.both (.dup 18 .one) (.add 222 .one))))))) (.add 269 (.both (.dup 252 (.add 18 (.both (.dup 36 (.dup 432 .one)) (.add 27 (.both (.dup 42 (.add 63 .one)) .one))))) (.both (.dup 128 (.add 50 (.both (.dup 48 (.add 64 .one)) (.dup 320 .one)))) (.both (.dup 30 (.add 540 .one)) (.both (.dup 56 (.add 754 .one)) (.both (.dup 81 (.add 135 .one)) (.dup 690 .one)))))))))), (9, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) (.both (.dup 18 (.add 40 .one)) (.both (.dup 24 (.add 79 .one)) .one)))))) (.add 7 (.both (.dup 8 (.both (.dup 12 .one) (.add 32 (.both (.dup 16 .one) (.add 32 .one))))) (.add 6 (.both (.dup 6 (.add 76 .one)) (.both (.dup 16 (.add 40 .one)) (.dup 22 .one))))))) (.add 111 (.both (.dup 216 (.add 8 (.both (.dup 18 (.add 24 (.dup 126 .one))) (.both (.dup 21 (.add 48 .one)) (.both (.dup 96 .one) (.add 204 .one)))))) (.both (.dup 320 (.add 16 (.both (.dup 16 (.add 112 .one)) (.both (.dup 32 .one) (.add 64 .one))))) (.both (.dup 140 (.both (.dup 28 .one) (.add 68 .one))) (.add 14 (.both (.dup 9 .one) (.add 84 (.both (.dup 14 .one) (.add 33 (.both (.dup 72 .one) (.add 177 (.dup 147 .one))))))))))))) (.add 629 (.both (.both (.dup 8 (.add 10 .one)) (.both (.dup 12 (.add 126 .one)) (.both (.dup 42 .one) (.add 90 .one)))) (.add 180 (.both (.dup 12 (.add 150 .one)) (.both (.dup 16 (.add 198 .one)) (.both (.dup 24 (.add 30 .one)) (.dup 86 .one)))))))))], addDigits 0x2000006144011904020040806100845300024048842988944080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005550000004444100010400050410005040120c21560241134112441174421d50510500100004510840084500d1485410314012c520804804251104401050611000100441aa4e186505080000d1b93800200008806208201000201888200400088809028008a000509024120142a0400000000808120020808001928200000008820200000002a6f2d9a28a08820208020882228000808495ca506d920040008e1537fb691ce3dfab7fc9a7338df1fdd3f4b7f9add39ba5a92e824148805403254a61804149801a09021a0d20d8800080292c821301105c04026b3011c520020104100820104030806044021530c00908c00e504030078400504201144228180022a11144a5c04a06cea920142906b88c0e521424d041c45714304048277a91115001d0e4588c1008255471357579061042140869bd576000100502052908d021a008089642108254847758487284002c0b6c06d228401a0422412a0292292482040c7b88863a20a08441b29302252a4a86926d20da4fb6f2c8a6cbeeaa9a5536fbeff79a47bd879edeb3fdea1ad7adbf1f72f33fadf359eeff99e7338d6bffd777d3f82f520bafbfd9f651cd6552ab97d36fe7f75dbf977f737a2d74fb7ffff27d3dff53b6f9490d024d04436885555df77ddd12526852030482926d16976d40cb890400a110904494524020580a02048161004204c45004966514b0050011009408718290284000215048140000284600400484142411002410412c1043008100000049ad924100304108500948c211208470c41205841040650c48210e42280e2e041002052a0003088866100924c4084083418000000002050c000220000004024400800ba2fbca8492516f25f66adb86ffb4160def788f3e73efe43565d6ca69a7294dfc6aeea69af286c2d9a7c71150e84a34ecc2f07041b51fc150b2d185ba75b489add75e556641782e32edc749ed40be6c1c0001351c4da43059ad4842100149a9d3596531291c00cd29d27122800c96425c305589344ca83104402c8f48061208b1304a005c8a603aab4c6a20896aca267a28a08881b292014d3a7e96523dc186c3f6fbc881aa4a8a8669e7bdeff69642a89f7acfdaedfac27236965df5fb699ded7dab7e89b7a78d53fdd3d616f9add72fe5f91586d5f946d45335f970805329845b0c6a8e412ddc804481a9ac821e2130190536da149155649a4904140865b8423000a024420535cc1b40e0080480620602110122081c7264000828811154a55058008439a61609acd04800931d2c4241e4d69425d6ca2492810d420300ad4906e2faed11eb24125830a2188222cdad178c7c1b1925c2c969d6a72020dbbf4ba8eaba2eecbecab195e5ab1c2ce6980829b4ea35000b4a9229043621d40a18265628a08cc5b28b0405020986922d0a9257a6f2d8aa8fcbca86c927bdebff9642ad8e9aceb2ffef52972d8fdf7aa329aca259ab3b8ba3739c61bdd37092f96dd75ad5bbd9b655996dde5b19f321921359c45709631e4525d9c854b0392c92df25b4490c36596504105484d904000041b8160904100100600d090041208004840258001500200848600c022c080000820014000441000e2206a14000140c098a920020808511928300800008820204008102a2f2c8a0a2488207c082088226800788d4958e5069b20015608e1167a36918a30cab6789a2728869a7833081e408001880a80a1015080810824942b7856549818757523200682c92c5a5482d001221100000020b30100525b3180000812000006161254c1050b4b52d5006055440750435041040008502080050001208007ab00054d03c30054100800428c20424b001805219a0084422128124404140204c0010090102383145390a61101009280041600d6044021d6000d230948d0852100185004800410502001010c120024360840f0402592420000020a04c041010000008000008000110250000049024205a4814051004509625b837bce76910365430232f70ef8410ae4614700995545691112440d01415c447925a24044d1134a1072e01249be8e4800524d68d4000422452002028c42810c220024020d0eb20ca690909114414bb6daa12cc7269492a5121204221a4920d26228260c2480412c1088240805240044a820000832402412ce04d40224920968840914a2492f425b47fd57e7fe86d5d2497ff6745d139ed7fe5550c273049a698c82894a16dd05fed370ae2118b8408cb2a922928920896820822100c2418c834860828ca4806b00822124b2882caa2b22b2ca2a2040a0a261228a1a8c1b287d36d1238b692fb4892ebaff2d8e682caaa86cd37ffeff69642a8869aceb2fdaa1296298e1e72a329acb259efa399e3338c63bfd771d6f92fd31a85b7d9e6518965d64b11d329e09359ac1309631a0d34d9c87cf2392c965b25b04904024924 744 0x2003eb2ca2b38be6fec2ffbaef69da6baef2d5fabbfda6d09100000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL36 : Grid := ⟨10, 1256, 0, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 71, 80, 83, 95, 104, 107, 119, 125, 134, 143, 159, 161, 167, 179, 188, 209, 215, 223, 239, 242, 251, 255, 269, 314, 323, 359, 377, 383, 404, 431, 447, 485, 503, 511, 539, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214]), [(0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (10, (.both (.both (.both (.dup 5 (.add 1 (.both (.dup 1 .one) (.add 3 (.both (.dup 15 .one) (.add 30 .one)))))) (.both (.dup 8 (.dup 15 .one)) (.add 17 (.both (.dup 4 (.add 10 .one)) (.both (.dup 37 (.add 57 .one)) (.dup 157 .one)))))) (.add 255 .one)) (.add 399 (.both (.both (.dup 48 (.dup 112 .one)) (.add 125 (.dup 115 .one))) (.add 300 (.both (.dup 40 (.add 100 .one)) (.both (.dup 76 (.add 196 .one)) (.dup 515 .one)))))))), (6, (.both (.both (.both (.dup 6 (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.both (.dup 18 (.dup 138 .one)) (.add 30 (.both (.dup 14 .one) (.add 39 (.both (.dup 15 .one) (.add 45 .one))))))))) (.add 4 (.both (.dup 40 (.both (.dup 8 (.add 27 .one)) (.both (.dup 55 .one) (.add 130 (.both (.dup 65 .one) (.add 145 (.dup 80 .one))))))) (.add 20 (.both (.dup 80 (.both (.dup 3 .one) (.add 245 .one))) (.add 2 (.both (.dup 153 (.both (.dup 36 .one) (.add 225 .one))) (.add 8 (.both (.dup 1 (.add 189 .one)) (.both (.dup 13 .one) (.add 397 .one))))))))))) (.add 539 (.both (.dup 7 (.add 20 .one)) .one))) (.add 755 (.both (.both (.dup 12 .one) (.add 84 .one)) (.add 204 .one))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 .one)) (.dup 18 .one)))) (.add 31 (.both (.dup 12 (.add 4 (.both (.dup 4 (.add 60 .one)) (.both (.dup 6 .one) (.add 27 (.dup 9 .one)))))) (.both (.dup 24 (.both (.dup 8 .one) (.add 49 .one))) (.add 3 (.both (.dup 10 (.dup 35 .one)) (.add 85 .one))))))) (.add 125 (.both (.both (.dup 18 (.both (.dup 12 (.add 24 .one)) (.both (.dup 33 (.add 66 .one)) .one))) (.add 2 (.both (.dup 35 (.add 12 (.both (.dup 49 .one) (.add 140 .one)))) (.both (.dup 7 .one) (.add 32 (.both (.dup 14 (.add 96 .one)) (.dup 40 .one))))))) (.add 198 (.both (.dup 24 (.add 12 (.both (.dup 144 .one) (.add 312 .one)))) (.both (.dup 135 (.add 81 (.both (.dup 27 .one) (.add 270 .one)))) (.both (.dup 26 .one) (.add 76 (.both (.dup 35 (.add 125 .one)) (.both (.dup 48 .one) (.add 300 (.both (.dup 56 .one) (.add 140 (.both (.dup 105 .one) (.add 312 .one))))))))))))))))], subDigits 0x924924924924924924924924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137f37ffffffff7ffffffffffffdfdfffffffffffffffffff7ffffffffffffffffffffffffffffffffffdffffffffff7fffff7dfffffdf7fffff7fffffffffdfffffdffec80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000001 10260 0x137f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH31 : Grid := ⟨10, 1849, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 154, 165, 209, 253, 297, 341, 374, 451, 517, 605, 649, 682, 781, 869, 913, 1144, 1221, 1309, 1375, 1397, 1529, 1573, 1749]), [(3, (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 1115 (.dup 160 .one)))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (9, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.dup 132 (.both (.dup 198 .one) (.add 594 .one)))))), (10, (.both (.both (.dup 44 (.dup 11 (.dup 22 .one))) (.add 759 .one)) (.add 913 (.both (.both (.dup 77 (.add 231 .one)) (.both (.dup 132 .one) (.add 396 .one))) (.add 462 (.both (.dup 22 .one) (.add 154 (.both (.dup 44 .one) (.add 220 .one))))))))), (8, (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 20 (.add 15 (.dup 40 .one))) .one))) (.add 205 (.both (.dup 30 .one) (.add 105 .one))))), (6, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.dup 5 (.dup 33 .one)))) (.add 55 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))) (.add 111 (.both (.dup 16 .one) (.add 28 (.dup 20 .one))))))], subDigits 0x91032148a1538842b8180868a803a04cea8784f58ad770f63f3f8bd7be652bf60ce7873762fda9bab4ffceda7feebffd37fef5f99efad5fbfb7cfffdffbffffdff6fff9e77bffffbbf97ffffffdfbfffefadfffffffbfefffffffffffffffbfffffffffffffffffffffffffffec 19136 0x1002000000000000000000000000000000800400000000000000040500000440010804010000c04511046c00273010019004801300c04004c641e0235d354091cc400227e60100815984740180741a00600e05213087018441078572bd61d46b759c831d9c750dc237d6739cefb9dc4631e66b1de7519d45999675d547d8f7f1dd7e71ef7f3fbc7fdedf7ffeff7fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH27 : Grid := ⟨7, 1708, 0, (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), [(1, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (5, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (4, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one)))), (6, (.both (.both (.dup 80 (.add 35 (.both (.dup 20 .one) (.add 40 (.both (.dup 160 .one) (.add 400 .one)))))) (.both (.dup 5 (.both (.dup 10 .one) (.add 25 .one))) (.add 65 (.both (.dup 140 (.dup 210 .one)) (.add 35 .one))))) (.add 835 (.both (.both (.dup 120 .one) (.add 280 .one)) (.add 840 .one))))), (0, (.both (.dup 220 (.both (.dup 660 (.add 33 (.both (.dup 66 .one) (.add 616 .one)))) (.both (.dup 44 (.add 77 (.dup 88 .one))) (.dup 154 .one)))) (.add 11 (.both (.dup 44 (.both (.dup 11 .one) (.add 33 (.dup 99 .one)))) (.add 440 (.both (.dup 176 (.add 154 (.both (.dup 352 (.add 440 .one)) .one))) (.both (.dup 231 (.dup 693 .one)) (.add 33 (.dup 33 .one))))))))), (7, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0x20020a00000a0002200002a00021a0a20aa02008002202a6a2020280a206002aaa1a2882808e8aa0f2ca129a8232a200aaba6842f8e229286802ea0946a2e90322c09a2ea00fea3026e8a00ca282d6e30b22a012be86803f8618aaee0090ab19e88ea448ee42e81002faf00eeab94efe3843faa907aaa70eaaa396e5e28fead29fe3c0bff0847eab2c7ea115febec8fefa48dfd68cbfc6d9abf6c49ece05ea7b0bfebabbfed853fafaabfa689fefb8bffafeefeba3bffb232ebbfb5ffbd36af2bcbfaaaaffba11afef92fbefc3e6ef1bbf7f5bfe76effbfae3ffd1ffeffeaffefdeff6f897f7fb9ffef67ffb723fefb7efeff27ff6eaf7ffdcbff6dfdffff2ff8ff37f7dbaff3f1ffffe7bfffebffff667febfefff7f6feff687eef9fffb76bfbe6f1ffef1ffeffefffde7ffffd27f7fcfdeef5affef1fefdfbfff1d57ffee39f76af7ff7eebfefe6ffbdfebfbff6ff6debfef67afffc7cffb723ff4f7bedbf25ed5d7fff2c2ff4d6ffefed5ff57e4ffceb3f67f4bf67abfe6f6f3fdfe5ffe7cafdfebbffef1e776fbeff6ebdffeeffffc761fe7fd7fdef7eff5e9ff5ebeffff7ffff7fbf7bfb6ff7e3bffd7bffceff7dff7e37efef7fafff7fff777fffff7effeef7eefb7f77f67ff7fb7ebfefffeeffffffbffff7dffce7bfeefafffefadef6f6ff6ff7ffe62d7fdfe6ef77e67f7fef7ffed37fffbfff7fbfffbf4e7fffa5fffef3fef7a7fffff7fffc1ffffe7ffffffffdcf6efffbffe7eeffffe6ffff7c7febefffffe67ff7fd7eeffff77dfd7ffebdfffffffdfff7fffefffdeedf7efeffffff5ff7fdffffffdffdfeffffffbfed7b7ffbfefffee67fffef6fffff7ff73fff7fffffffeef7ffedfffffffff7ffffffeffffffffffcfffffedfffffefffbfffffffff7fffffffffffff65fffffefffdfffffff6ffffffffffff7fffffffff6efffffffffffffffff7fffffffffffffffffffffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffdffffffffff7ffffffffffffffffdffffffffffffffffffffffffffffffebffffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffdfdfffffffffffffffffffffffffffffffffffffffffffffffffeffffdfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffefffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffffffdfffffffddfff7dffffffffffffffff7ffffffffffffffffffffffff7ffffffdfffffffffdfffffffffffffffffffffffffffffffffdffffffdfffffffffffdfffffdffffffffffffffffdffffdfffffffffffdfffffffffffdfffffdfffffffffffffffff7fffffffffffffffffffffdffffffffdfffffffffdfffff7dffdff7fffffffffffdfffadfffff5ffffffffffdffffffffffffffffffdfffffffffffffffdfffdfdfffffff7fffdfffffffffffffffdfffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffff7fffffffffffffffffffffffffffdffffffdffffffffffffffdffffffffffffffffffffffffddfffffdfffffffffff7ffffffffffffffffeffffffffffffffffffffdffbffdfddfffffffffffffffffffffffbfffeffffffffffffdffffbffffffbffffffffffffffffffffdffffffffffffffffffffffffdffffffdfffffffffffffffffbfffe7ffffffffffffffffffffffdfffffffffffffffff7fffffbffffffffffff7ffffffffffdffffffffffdfffffffffffffffffffffffffffffbffffffffff7fffffefffffffffffefffffdfffefffffffffffffffffffffffffeffffffffffeffffffffffbffff7fefffffffffff7ffffefffffefffdff5fffffffffffffffffffffffbffffffffff7bffffeffffffffffbf7ff7fffffbffffef7ffffffffffe77ffff75fffff7ff7fbff7ff4bffff6ffffffffb7fbfffbffffff6fffff65ff57f5fdbffffdfff7ffbfdfffdddffbfffffffbbffdffdffbf7bff7f77ffdee7fefe4ffdfefffd76dffeb77ffef3dffbfd5fbfe77ffdf33ffffe5ffed6fffdcfb7ffb8ffff76ff9f31fffbb9fff733ffbe61d3fd63fde98d7bfec7fdbb4fffd9d7fbb15fcdff0f9ce31fedf6ff67f39febc85f57ecffff07bd1facfdd549fb4ff37d79ddff1e31b8b677ff5f6fb9480bffb807d9731fdcebaffb518f51f2bdd3fa66d1d85fda801f4a807f37286b5a885ca709b74c895a9c0164f919fed440ae2927d69c03ef42a370d0a9e25a05d02100f1c08ce6e35a76841721864d6ac25e0f80380605b9b410302030d70520fb4121581622b4a60034000108000010000618000388010450810784b00580200046040c81281465801c40c8c4050849090040a400ab0a02064920fd080190200488480a006100680003104000200008 740 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH15 : Grid := ⟨7, 1853, 2, (0, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 310, 315, 415, 475, 555, 625, 635, 715, 835, 955, 1115, 1255, 1435, 1675]), [(1, (.both (.dup 256 (.dup 128 .one)) (.add 896 .one))), (6, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (3, (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one)))), (4, (.both (.dup 42 (.add 7 (.both (.both (.dup 7 .one) (.add 28 .one)) (.add 112 .one)))) (.both (.dup 224 (.add 21 (.both (.dup 84 .one) (.add 196 .one)))) .one))), (7, (.both (.both (.dup 44 (.both (.dup 22 (.both (.dup 11 .one) (.add 99 .one))) (.add 209 (.dup 88 .one)))) (.add 88 (.both (.dup 99 (.dup 297 .one)) (.add 66 (.both (.dup 66 .one) (.add 220 .one)))))) (.add 682 (.both (.dup 231 (.dup 462 .one)) (.add 363 (.both (.dup 176 (.dup 352 .one)) (.add 264 (.both (.dup 220 .one) (.add 440 .one))))))))), (0, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], subDigits 0x28448341068031671859f5c869a7947d65d339f7453d36575dc71e5d77db79f78551b5d779f74779c5d25df39d4df7dd75355e59c7df79f7df5de7974df4d761dfdd79f5dd5df7977d7fdf7dd79f7fffd77df7df5ff7d77df7ff7df7bf7dffdffdf7ff7df7df7d77df7de7df7df7df7df7fefdf7df7fbfdf7df7df7ff7dffdffff7df7dffff7dffffffffdffdf7df7dffff7ffffffff7dfffffdffdffff7ffffffffffffff7ffffffdffffffffdf7ffffffdffdffff7fffffffffff7fffffffffdfffffffffffffffffff7fffffffffdfffffff7dfffffdffffffffffffffdfffffff7ffffffdfffffff7ffffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffe 13848 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000020000000000000000000000000000000000000000000000000000800000000000100800000000200000000000000000000000000000000000000000000000000000800000001000000000000000000000000000000000000000000000000000000020000020020000100000000101000000008000101060000004200000120000004820001024810000020840000100000020820021044000008820000000001800820028001020000000100000821900000220000000000000328a0800110124000080800104406000002020004010100420880c0010040c080cb212003a402120412020c801c2420cb048010b096184cc803089330030150004e952952bd5732080892590905e021a2c1aa004031d24124138d4c1a4acd91110b3a9e00901905286178c4d511f4423c37fb64be4fdd541fede78adda2dea17efdbf94bfefbeda49fafb4d9ffd7fc7bb36bfce9df37ffba74aeffa7b00f7bb2cbc5fa575596fe22a783be2380bcb0c1cd827c0e3a216485816cfe17e5fee94feefff4e0f7abf64ddf9cf9e1ffdf2cbdff7fd7d376bfbeb9ff5fff57bfefbf7bdfffd7bfbefffbfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH34 : Grid := ⟨10, 1711, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 220, 297, 319, 341, 374, 385, 429, 451, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(10, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.both (.dup 165 .one) (.add 385 .one))))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (6, (.both (.dup 84 (.add 14 (.both (.both (.dup 7 .one) (.add 35 (.dup 28 .one))) (.add 315 .one)))) (.both (.both (.dup 7 (.dup 28 .one)) (.add 63 (.both (.dup 14 (.add 140 .one)) (.dup 210 .one)))) (.add 833 .one)))), (4, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 .one) (.add 33 .one)))) (.add 39 (.both (.dup 16 (.both (.dup 24 .one) (.add 72 .one))) (.add 30 (.both (.dup 64 (.add 90 (.dup 96 .one))) (.both (.dup 70 .one) (.add 210 .one))))))) (.add 639 .one))), (7, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.both (.dup 24 (.add 32 .one)) (.dup 96 .one)) (.add 224 .one)))))], subDigits 0x80000408502040d110122c1989b0848303ecdb3970871b94fe4d30098681c14f1e8d4dec454fb7dff7475611aec67bbc0bb1144efb53ef5ecc3bafffff8d7f572f94f3c0d5db04465dc1907b5b25f57fffff75deffab7ffefbb6bf2bbb7e6ffbdfc9aeafdfbfedefcfef5ffffff775ab41fdbf655ffd59fd7f7ffffffde9faffffff3dfbf2f7a3ff7ff5967fbafffffeff9bedd7ffeedd7bf5ff53fffdff7f77bf5fffffffdf7fbdfbfffeff7bddfdeff7ffddff9fbf7ffffffdffd7ffffbfffffff26bffffffffffffffffffffffffbfdf7fffffaffffffffffffffeffffffffffffffffff57ffffffeff7fefffffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 15400 0x200000000000000000000000020008000000000018000000000000000000000000880000000000000000000000000000000000000000000000000080000040000000000000000000008000000000000000004a00000000000000000000000020028000000200001020020800004a02000008080088000000000000228800000010002000024408928c100202080e022a63018886130c202be02101eb0d34a19128741e08fef2840a0d2a221e54a8012428db56812bc26a9ba99a9563b1aec7ac46edda544ea76e3fed5edf1f977ffee9dbb7cefdf7ddebf7f9ffbfdfff2add6fbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH36 : Grid := ⟨11, 1591, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529]), [(0, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (11, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (10, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.both (.dup 165 .one) (.add 385 .one))))), (2, (.both (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.dup 70 .one)))) (.add 56 (.both (.dup 168 (.add 21 (.both (.dup 84 .one) (.add 420 .one)))) (.both (.dup 161 .one) (.add 385 .one))))) (.add 889 (.both (.dup 112 .one) (.add 448 .one))))), (6, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 .one) (.add 33 .one)))) (.add 39 (.both (.dup 16 (.both (.dup 24 .one) (.add 72 .one))) (.add 30 (.both (.dup 64 (.add 90 (.dup 96 .one))) (.both (.dup 70 .one) (.add 210 .one))))))) (.add 447 (.dup 112 .one)))), (3, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 5 .one) (.add 33 (.both (.dup 20 (.add 105 .one)) (.dup 35 .one))))))) (.add 223 (.both (.dup 24 (.add 32 .one)) (.dup 96 .one)))) (.add 447 (.dup 112 .one))))], subDigits 0x401001000400012a0c5419b490c92e1a0d368548b5820c6c324c0583c0b804271021102d12892297481900100b80a449205e795a90aee8124c649bd93ce6db3cfe79bddfddfef7eedfc7df6fd7cd3dfffd37f7fc3dabffe5fe5ddffe7fb7eeffedfdfbf7fff7ffffdfffffffffbffffffffe5ffcbffffffffdffffffb7bfffff9f7ffffbfffefffff7ffd9fdfbefffffeffffffffeffffffffffffffedffffedff7fff5dffffbfffff3ffffffbffffffefffffffbfffffdfffffffb5ffffffffffff7ffffbfff3fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 15164 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000008000201000040000080002000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000002000000400040040000001000000000400000010000000241000000100000040000000040000000000006400100020000001080000400020040004000060400100080224001440001402502080002105001900200001100000a01052401024c0000000007265004020004981301200001000001000014001460315544000c205450404010440000084800010404030107053011010011041800604013048c0105100030510c110044300813031003d404d97076c01160c5355a4c1442454575911951144504914134582767454754cd5334764d31062d50964564505a411c1c520a92000816bf7455bc5ec6621561760520114b641acd36910d94e956fdb751c53f7f7ff1556534db78655dad96d57fd5dd7d574e7d56f86cd5d77e7f5ad4e7efa546d53b7dffddbf5fdd7edfed5fefe67dff7fe7dbf7f7ddff75fbdff77fdd9ff7f55fdf7e971f75f7fb15dbcdfb7fff7ff7ff7fbfff77fbfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL19 : Grid := ⟨7, 1289, 0, (10, [0, 1, 2, 3, 4, 8, 15, 24, 95, 251, 319, 349, 559, 639, 699, 719, 809, 839, 863, 895, 944, 959, 971, 1007, 1049, 1079, 1119, 1151, 1199, 1214, 1259, 1279]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.dup 6 (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.both (.dup 20 (.add 24 (.dup 34 .one))) (.both (.dup 27 (.add 42 .one)) .one)))) (.add 209 .one))) (.add 4 (.both (.dup 35 (.both (.dup 20 .one) (.add 95 (.both (.dup 40 .one) (.add 89 (.both (.dup 126 .one) (.add 451 .one))))))) (.add 11 (.both (.dup 432 (.both (.dup 20 (.add 92 .one)) (.both (.dup 54 (.add 308 .one)) (.dup 152 .one)))) (.add 2 (.both (.dup 10 (.both (.dup 17 .one) (.add 132 .one))) (.add 9 (.both (.dup 16 (.add 69 (.both (.dup 80 (.add 144 .one)) .one))) (.both (.dup 5 .one) (.add 45 (.both (.dup 198 .one) (.add 873 .one)))))))))))))), (7, (.both (.both (.dup 12 (.add 1 (.both (.dup 3 (.add 1 (.both (.dup 6 .one) (.add 57 .one)))) (.both (.dup 72 (.add 26 (.dup 140 .one))) (.both (.dup 2 .one) (.add 6 (.both (.dup 36 (.add 280 .one)) (.both (.dup 120 .one) (.add 412 .one))))))))) (.both (.dup 25 (.add 4 (.both (.dup 40 (.dup 130 .one)) (.add 2 (.both (.dup 3 .one) (.add 18 (.both (.dup 24 (.add 31 .one)) .one))))))) (.both (.dup 63 (.both (.dup 26 .one) (.add 125 (.dup 189 .one)))) (.add 35 (.both (.dup 18 (.both (.dup 48 (.add 108 .one)) .one)) (.add 48 (.both (.dup 5 (.add 316 .one)) (.both (.dup 24 (.add 172 .one)) (.both (.dup 30 (.add 236 .one)) (.both (.dup 66 (.add 300 .one)) (.dup 140 .one))))))))))) (.add 524 (.both (.both (.dup 72 (.add 75 (.both (.dup 48 .one) (.add 168 .one)))) (.both (.dup 81 (.add 150 (.dup 189 .one))) (.both (.dup 100 (.add 15 (.dup 260 .one))) (.dup 42 .one)))) (.add 525 (.both (.dup 14 (.add 70 .one)) .one)))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) .one))) (.add 34 (.both (.dup 12 (.add 1 (.both (.dup 24 (.dup 48 .one)) (.add 6 (.both (.dup 21 .one) (.add 58 .one)))))) (.both (.dup 25 (.add 10 (.both (.dup 11 .one) (.add 35 .one)))) (.both (.dup 14 (.add 15 .one)) (.dup 55 .one)))))) (.add 125 (.both (.both (.dup 18 (.both (.dup 12 (.add 24 .one)) (.both (.dup 27 (.add 99 .one)) .one))) (.add 2 (.both (.dup 40 (.add 7 (.both (.dup 25 .one) (.add 105 .one)))) (.both (.dup 6 (.add 82 .one)) (.both (.dup 12 .one) (.add 61 (.both (.dup 35 .one) (.add 99 .one)))))))) (.add 174 (.both (.dup 45 (.add 15 (.both (.dup 75 (.add 90 .one)) (.both (.dup 270 (.add 315 .one)) .one)))) (.both (.dup 28 (.add 50 (.both (.dup 70 .one) (.add 162 .one)))) (.both (.dup 16 (.add 84 .one)) (.both (.dup 24 .one) (.add 132 (.both (.dup 120 (.add 288 .one)) (.dup 144 .one))))))))))))], subDigits 0xffffffffd800000b6fbffffffffffffffffff9ffdfe1800012db6fffffffd77ff7fffffffffffffffffffffffffffff7ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000027fffff4904000000000000000000600201e7fffed249000000028800800000000000000000000000000000800000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0004000027fffff4904000400000080000000600a01e7fffeda49000000028804800000000000040004000000000000800000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000001d92 5840 0xfffffffffffffffffffffe26efffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec89c0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH23 : Grid := ⟨8, 1641, 0, (11, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), [(8, (.both (.both (.both (.dup 35 .one) (.add 105 .one)) (.add 245 .one)) (.add 525 (.dup 560 .one)))), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (1, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (2, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (3, (.both (.dup 20 (.add 5 (.both (.both (.dup 10 (.dup 50 .one)) (.add 5 .one)) (.add 110 (.dup 40 .one))))) (.both (.dup 80 (.add 235 (.both (.dup 40 .one) (.add 240 (.dup 160 .one))))) (.both (.dup 210 (.add 100 (.both (.dup 105 .one) (.add 525 .one)))) (.both (.dup 40 .one) (.add 955 (.both (.dup 140 (.add 160 .one)) .one))))))), (5, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0x6000000000002000000000000000000000000000000000800000000084002000000409000000000000000000000410000000600040000061104000000000000000000a00018020000080040c0400040048104c028000000000000000100c080900100001406400002a01a602000411081483204034080822b0008888000084344000142249c521040000002010000000001010014d600000001240e8420508009000000944310218080a00a80000824000200400000040108108c920840220131008422120610082000000104003010000002002088402640188c4424390100010628002c2020244a880000b1048008201038848322203a90c60090004406501801b5d2020039880027a54896086259a10b806188a8042200628825907001290480002052e4021410909800d810d4461751c0704c0641105a182360f80f0aa810a2d0477d198c924b312808aa2463a104888814941c4980d03518c32410b884060d708d4c0611d65bcc824106298ac212b2fa1b8521a03012cc8103ebaca20e3ab96da5112421400d4b28b90c82452c9104e64a418542a2513b141a0412da14452bee1d984d3a62538c698c13250d0234f328c526393609744206f5ac9a470673b120d22435667896a32ba9802a9a82a98c3aa993da868aeb429f84b22b2e5b7cff4f51aefcd27d29d824f671110fc171553588a1e6713d97ed327d28fcfdfc3f1992e82275a6809ae2a00286c448b2349e42a2622e848fa35318064491701b5d5096f5590642e4a05816d36758689d6ea6bf1b0403b52ae8299ee01611f096843208660f69b08e70a2c3728750823fa3f5e44ac73319c45b42e75fa9aa7f26a86eaa6d6abcceeb65aee1a8feacbbabaa6277a432d8d41cb7fff423d4daa65b7fb933ebd5d4f75419de411e1e1e1345eadebfad2ae6fa23cdaebba7188e6aeaf8bc83eeda18acfd1f9b76465fbfc2ebfc4666df5b967ace49427cff6ec9f486f4a6bf4fb010866fd0f5de8e65bf88fc4fcfa7a59a3d072ad5d1f22337aff4fe6f0fc880efaf2b9bc4fd2d03cbe6fa09128651603c998fe1f07c0bf8f1e268b60de1f1ffdc069173f98d2dcbbbb06cee0fb86b3c8fa5c9f93c7fa4b3f8ff9f81c1cdec02f7f5d9de0e053298789febfbaf8a3d37855b7e7fdd929ef6aeb37bd8cea377babae97eedbfd1efbdffd7bb9f7385ca8e7ebd77fdd9fcfa7daf195fffff7bba7ab7ef7be7fd8f3b77fd2feff3bffffefdf9bfdfefb6feddfd7ddfbffbfeefadf6fdbbfeeefcf9defeed58ff77f8df7f7fffffbfe9fbffdfffb7f9fffe7dfefddc2e7fffbf7effbfffbfbef7ff5efffff57f7fdbf7efdffefdfbff7bfffff6fbffefbeffbfffb7cffffffdbfbffbefbbbffffffffdbfef7ef5f7bfbfffeff3ffdff77f7ffefff77ffffddfff3fd7ff5dfff7d5fbffff37fffcffaedfdfeb3fffbfffffdffb3fffff77fffffffe35ffd9dfbfffffffffffdfffddebe7febffffffbfffefffffdfeffffffeeffffbffffffeefdfffbdffffffffeffeffff7effffffedfffffeffff9cf5ffffdffffffaffffffff7fdffffffff7fff7ecffbfffffffefffffffeffffbbf67ffffefffffffffffffffeffffbfffff7fffffffbbf75bffedffffbffffdffffffbf7ffffffdffffffffbbfffffffffb9ffffffffffffffffffffffffbffffeffffffffffffbfffffffecffffffbffffeffffbffffffffffffffffffffff7fffffffffffffffffdffff7fffffffdfffffffffffffffffffffffbeffffffffffffffffffbffffeffeffffff7ffffffffffdfffffdfffefffffff7fbffffffffffffffffffffbfeffffffffffffffffffffffdfbfffffffffefffffffffffffffffffffffdfffffffffffefffffffffffff77ffffffffffbffffffffffffff7fddffffffffeffffefffffffffffffffffffffffffff7ffffffffffffffffbfffffffffffffffffffffffefffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffefffffbfffffffffffffffffffffffffffffffffff7ffdffffffffffffdfffff7f7ffffffffffffffffffffffffffffffffefffffbffffefffffdff7f7fdfffffffff7ffffffffffffffffffffffbfffbfffffffffbffffffffefffff7ffffffffffffffffffefffdfffdfffffffedffffffffff7ffffffffffffffffeffffffffffff7feffffefffffefffffbffffffffffff77fffffffffffffffffffffffefbdfffff7fffff7fff77ffffffbffffefffefffff7fffdfffffffdfffff77ffffeffdfffffffeffdf7ffffffffdfffffbffffdfffefffffbfffbffffeffeffbffffefffdffff3ffffdffdfdfffffff3fefffeffdf7bfd7fbff9fffff7df7bd5f9ff3febfdfefdffdffbfff9ff3fefdf7fbf77fcfffffaafbfe7f8ffbbf7feff7f7defbdfef4f7bff7dff99f7def6ff7f977bef77e7f9fe1cb7dff9bf7df77feffcffbeb3fafb6e31afafc3bdf69b63dabf5f5befb5dfb4ff0fd3ee795fc3cc7cb7bddfdef17c3ddda1df7ca78ca6caa29a7bc7e2e51dcfa4e320f0da4fcf60a67bee91e8be42962b4970cd3ee7b1789520c65145410f11e1bc9b2cc3004 1100 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL34 : Grid := ⟨13, 1092, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 27, 29, 31, 34, 39, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 99, 107, 111, 119, 125, 127, 134, 139, 159, 167, 174, 188, 191, 199, 223, 224, 242, 251, 255, 269, 279, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 479, 503, 511, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079]), [(0, (.dup 1001 .one)), (13, (.dup 572 (.dup 286 (.dup 143 .one)))), (10, (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 7 .one) (.add 22 .one))))) (.add 8 (.both (.dup 6 (.both (.dup 9 (.add 66 .one)) .one)) (.add 12 (.both (.dup 14 (.dup 15 .one)) (.add 33 (.dup 9 .one))))))) (.add 134 (.both (.dup 40 .one) (.add 249 .one))))), (4, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 36 .one))))) (.both (.dup 3 .one) (.add 63 .one)))) (.add 4 (.both (.dup 40 (.both (.dup 11 .one) (.add 27 .one))) (.add 22 (.both (.dup 1 (.dup 53 .one)) (.add 3 (.dup 5 .one))))))) (.add 83 (.both (.dup 72 (.add 6 (.both (.dup 6 .one) (.add 18 (.both (.dup 12 .one) (.add 135 (.dup 45 .one))))))) (.both (.dup 21 (.both (.dup 105 .one) (.add 300 .one))) (.add 42 (.both (.dup 154 (.both (.dup 98 .one) (.add 360 .one))) (.add 2 (.both (.dup 7 (.dup 432 .one)) (.add 12 (.both (.dup 20 .one) (.add 130 (.both (.dup 28 (.add 150 .one)) (.both (.dup 54 .one) (.add 242 .one)))))))))))))) (.add 719 (.both (.dup 252 (.dup 36 .one)) (.add 90 (.both (.dup 24 (.add 30 .one)) (.both (.dup 49 (.add 86 .one)) (.dup 214 .one)))))))), (9, (.both (.both (.both (.dup 5 (.both (.dup 1 (.both (.dup 2 .one) (.add 14 .one))) (.add 4 (.both (.dup 3 (.add 22 .one)) (.dup 35 .one))))) (.add 11 (.both (.dup 42 (.both (.dup 2 .one) (.add 6 .one))) (.add 16 .one)))) (.add 62 (.both (.dup 64 (.add 1 (.both (.dup 16 .one) (.add 96 (.both (.dup 24 (.add 32 .one)) (.dup 160 .one)))))) (.both (.dup 18 (.both (.dup 27 .one) (.add 99 .one))) (.add 49 (.both (.dup 15 (.add 293 .one)) (.both (.dup 21 (.add 77 .one)) (.both (.dup 23 .one) (.add 131 (.both (.dup 36 (.add 81 .one)) (.dup 205 .one))))))))))) (.add 566 (.both (.dup 9 .one) (.add 63 (.dup 10 .one))))))], addDigits 0x2000000002000000000000000000000000000080082881082080002fc0000000000000001fc7fdffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000080000080000000000000000000000000000000000030cf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffff7ff7d77ef7df7fffd03fffffffffffffffe0380200000020000000000000020000000000800022820000000000000010cf3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffff7ff7d77ef7df7fffd03fffffffffffffffe0380200000020000000000000020000000000000022020000000000000010cf3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffff7fffdd7dffffffffffffffef32c00000002000000000000000000000002000000000000000000000000000000000000000000000000002000000000000002000000000080002282000000000000000002000000002000000000000000000000000000080082881082080002fc0000000000000001fc7fdffffffdffffffffffffffdffffffffffffffddfdfffffffffffffffffdffffffffdfffffffffffffffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802 3288 0x10cd3fffffffdfffffffffffffffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802000000000000ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffcf30800000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL17 : Grid := ⟨6, 1360, 0, (12, [0, 143, 286, 429, 572, 715, 858, 1001]), [(0, (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 88 .one))) (.add 176 (.both (.dup 242 (.dup 330 .one)) (.add 77 (.both (.dup 33 .one) (.add 319 .one))))))) (.add 143 (.both (.dup 44 (.add 187 (.both (.dup 308 (.dup 528 .one)) (.add 704 .one)))) (.both (.dup 660 (.both (.dup 66 .one) (.add 330 .one))) (.add 99 (.both (.dup 121 .one) (.add 429 (.dup 297 .one))))))))), (3, (.both (.dup 3 (.both (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) (.both (.dup 18 (.add 40 .one)) .one)))) (.add 104 .one))) (.add 13 (.both (.both (.dup 108 (.add 40 (.both (.dup 18 (.dup 198 .one)) (.add 27 (.dup 54 .one))))) (.both (.dup 160 (.add 50 (.both (.dup 24 (.add 32 .one)) .one))) (.both (.dup 162 (.add 34 (.both (.dup 81 (.add 357 .one)) .one))) (.both (.dup 22 (.dup 76 .one)) (.add 14 (.both (.dup 5 (.add 287 .one)) .one)))))) (.add 931 (.dup 270 .one)))))), (2, (.both (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 28 (.add 18 (.dup 52 .one))) (.both (.dup 2 .one) (.add 40 (.dup 202 .one))))))) (.add 8 (.both (.dup 320 (.add 31 (.both (.dup 88 (.dup 152 .one)) (.add 24 (.both (.dup 36 .one) (.add 256 .one)))))) (.both (.dup 35 (.add 26 (.both (.dup 105 .one) (.add 490 .one)))) (.both (.dup 50 (.add 141 (.dup 200 .one))) (.both (.dup 72 (.dup 369 .one)) (.add 9 (.both (.dup 2 (.add 142 .one)) (.both (.dup 19 (.add 206 .one)) (.dup 468 .one)))))))))) (.add 699 .one)) (.add 799 (.both (.dup 96 .one) (.add 320 .one))))), (6, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 22 (.dup 30 .one)) (.add 7 (.both (.dup 3 .one) (.add 29 .one))))))) (.add 20 (.both (.dup 3 (.both (.dup 11 .one) (.add 39 .one))) (.add 24 (.dup 19 .one))))) (.add 79 (.both (.dup 4 (.both (.dup 12 (.add 16 .one)) .one)) (.add 1 (.both (.dup 9 .one) (.add 24 (.dup 15 .one))))))) (.add 125 (.both (.both (.dup 18 (.both (.dup 12 (.add 24 .one)) (.both (.dup 60 (.add 66 .one)) .one))) (.add 2 (.both (.dup 40 (.add 7 (.both (.dup 24 (.add 81 .one)) .one))) (.both (.dup 12 .one) (.add 32 (.both (.dup 29 .one) (.add 64 (.dup 64 .one)))))))) (.add 174 (.both (.dup 100 (.both (.dup 20 .one) (.add 50 (.dup 350 .one)))) (.add 24 (.both (.dup 60 (.dup 156 .one)) (.add 108 (.both (.dup 135 (.dup 513 .one)) (.add 16 (.both (.dup 21 (.add 56 .one)) (.both (.dup 88 (.add 112 .one)) (.dup 308 .one))))))))))))))], subDigits 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400410010010000000010040010002000000000150400000000410400400000000001000000002001401000040000400400000400000000000400042000010000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000001000000010040000000000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000000000000000000040000400410010010000000010040010002041000001150400000400450400440000000001000000002001401000040000400440000400040000000400042000012 9968 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000001400410010050000000010040010002000000000150400000400410400400000000000000000002001401000040000400400000400000000000400042000010000040000400410010010000000010040010002040000001150400000400450400440000000000000000002001401000040000400440000400040000000400042000011ffffffbfeffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000400410010010000000010040010002000000000150400000000410400400000000000000000002001401000040000400400000400000000000400042000011ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH28 : Grid := ⟨10, 1721, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 154, 165, 187, 209, 220, 253, 319, 341, 374, 385, 429, 451, 517, 605, 649, 682, 693, 759, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(10, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.both (.dup 165 .one) (.add 385 .one))))), (5, (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 30 .one)))) (.add 30 (.both (.dup 160 (.add 45 (.both (.dup 40 .one) (.add 80 .one)))) (.dup 70 (.dup 105 .one))))) (.add 415 (.dup 420 .one)))), (7, (.both (.dup 16 (.add 3 (.both (.both (.dup 12 .one) (.add 36 (.dup 24 .one))) (.add 108 .one)))) (.both (.both (.dup 7 (.both (.dup 6 .one) (.add 27 .one))) (.add 1 (.both (.dup 3 .one) (.add 8 (.dup 60 .one))))) (.add 139 (.both (.dup 64 (.add 20 (.dup 96 .one))) (.dup 140 .one)))))), (4, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.dup 32 .one) (.add 56 (.dup 40 .one))))))], subDigits 0x210000080000000000000000000000200002008400000016000500484c808934aa0904c358640600c8944430704da4bb891cedc96fc68b8c822924986f08fa89aebacb0e25efc2ccca9cfae9dfdffdf7cf5f2ffc4db5beeabb93d9fb2a4a673a5f6fffe7fd7fee7feffefcbf5dffd7fbfff7d7fff77b7dffeff7ff757fdbfdfff7fff3afefab9fe5f7ff3fbefae77efe7fbfdffffabff77f9fbffdf7e7fe7ed777bddaffff7ffaf7ff7fbffe6bffefeff3fffeff7beefffbaffffffefeffbffdfffbfffbbffefb3fff6efffffffffffffdffff7f47ffffffdbffffffffffffffffffffffebfffffff7faffffffeffeffffffffdfffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffffffff78 16088 0x100000000000000000000000000000000000000000010000010000000000000004000000100000004000000000000000000000000000001000000000020000000000000004000000000000000000000000100000000000000000004000000000040000100000000000000000004000000400000000400000000000000008004001010000000010000010000000010000400000000000004000010110000100025001004100100000000104800002300000418140008d0045004015511412002410003440554814044013047433d0458003451553253e5355055115555beb77d675615355154d7c35075544179df75b3d159924c5df4cf5557875df5d5e8d5ff7d5e55678f45e79dff57df257d9d57f5f7de3d179e7fffdffcf5fe745f5eff7bdbf5968f57d57fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH24 : Grid := ⟨13, 1617, 0, (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1397, 1529, 1573]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (2, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 132 (.both (.dup 198 .one) (.add 594 .one))) (.add 825 .one))))), (4, (.both (.dup 112 (.add 7 (.both (.both (.dup 42 .one) (.add 98 .one)) (.add 322 .one)))) (.both (.both (.dup 21 (.both (.dup 14 .one) (.add 56 .one))) (.add 245 .one)) (.add 497 (.dup 168 .one))))), (8, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.dup 32 .one) (.add 56 (.dup 40 .one)))))), (5, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.dup 5 (.dup 33 .one)))) (.add 55 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))) (.add 111 (.both (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)) (.add 112 .one)))))], subDigits 0x81723048c56215e03351c240c786c5b82fbe57ed74efd63cfef8c57fd6ee7b77b2fb6fbaff7abf43ffc3fbfbff7bf9e5f5df9d7c5da7ffddfb7bff75fffbf7fbdbfaf9fdd3bdbff3fdefff74ddcbf77ffdffe87fdffcbdff7bffff755fb65f3df95dbfbfff7ffffbadf7ff7ffff7fffeffbdfffff7ffbefdfffbfdffeffff7ffffffffffff7ffffffffddffffffffffff7ffefff7fffffff7ffefffffffdfffbfffffff7ffd5fdfffffffffdfff7fffffffffffdf7ffffffffeffffffd7feffffffefffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffdffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 16872 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000000000000000000040000000400000000040000004000000000004100004000000100000100004000004004000000000000000401044000000000000001140040005000000000000000040104044004004005100041004000000401080000100014011440010054000000d4000415414411401505001110400000114000014011001401114500140554081410504114110401401d1401150544150219451071441441054114144155455441441c54110401001445010054051751010055551542555c425051554115d17510dd00554714175331146c711c0ec130d61451745055815734501413596915b1551e351cd5c1c577fd55b478d555edd155e4df7527dd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH32 : Grid := ⟨9, 1505, 2, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979, 1144, 1177]), [(4, (.both (.dup 60 (.both (.dup 20 .one) (.add 200 .one))) (.add 620 (.dup 180 .one)))), (9, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 .one))) (.add 935 (.both (.dup 165 .one) (.add 330 .one))))), (2, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (5, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (7, (.both (.both (.dup 21 (.both (.dup 7 .one) (.add 14 (.both (.dup 42 .one) (.add 84 (.dup 84 .one)))))) (.add 63 (.both (.dup 378 (.add 182 (.both (.dup 126 .one) (.add 315 .one)))) (.both (.dup 70 .one) (.add 245 (.dup 105 .one)))))) (.add 1127 (.dup 126 .one)))), (0, (.both (.both (.both (.dup 21 (.both (.dup 7 .one) (.add 14 (.both (.dup 42 .one) (.add 84 (.dup 84 .one)))))) (.add 63 (.both (.dup 42 (.add 308 .one)) (.both (.dup 63 (.add 182 .one)) (.dup 70 .one))))) (.add 560 (.both (.dup 63 .one) (.add 189 .one)))) (.add 938 (.dup 189 .one))))], subDigits 0x79011c5aa9653c813c657714884187b378dec629838b452dcb04fddc9a3cafb8a893bdee36d1a174ce3c910c42b24f1dc98176746da5bb7dd7cedbf79c5235aae7fbee69248f3561c3c1e853f1fbbb2f9ebbc9eef77bfbfefdb4dbabeef35bff7fcdc8976daeb67bbd4bffbffff9bfdf7ffddeef7ebbffbedb77ffddfbfffffbfcb2edadf6dff7f95ff7de7b3dffffffff5feddf7fffdf7efebbff7ffffefd9fffb5b7fb7ffffbb7dbfff79ffffff3fbffbf7ffdfbffefff7ffeffdfffff7ffff7fbfffff7fffb7dfef7ffeefffb7ffb7ffffffffdffffffffffffffffffdfffffd7ffffff7dffde7fffffffffff7ffffffbfffffdbfffff7ffffbfdffffffdfeffeffffffefdfffff7fffffffffffff7fbfffffffffffffffffffffffdbfb7fbffffffffbffffefffffffffffffefffffffffffffbffffffeffffff7ffff7fffffffffffffffffffffffffffffffffffffbffffffffffffffff7ffffffffffffffffffffffffffffffffbffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 11780 0x40000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800001020000000000000000000000000000000000100000000008000000000000000000000000020100004000000000000000008000000000000000000000000000000100000020000804000000000000000000000000000004000000000200000020100000000000000008000000000800000000020000000000000008200004000040800000100000800010000000000000000300000000000004000000800004000001000000000000800800128000000000000200024040000130100000020b2120400010000004014000800080000000000080006890080000822000400412000402200000000a004408020a0c2008000000091241a0000040024801002910104200020481c2000188404810010410220122482c820b2c02c1543001241300038000443e6000910008331b0ca0851135090092c105b4c802b400048166015b80408599000ee0a106d961b6d82282ea243ada2004318041130012dd0823c82c30a18c30c74cb408ac02ab404018c5825bd484b13d8c28420298f1ce2c79bad562a41afa1cd1d5724d6d00033cf10bb9b6c70f958144e37317fac52bbe58a5d601dff39b3caed92cfe6025fec175b7d860ea6922f6df63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL30 : Grid := ⟨13, 959, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 799, 809, 944]), [(0, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (13, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (9, (.both (.dup 12 (.add 1 (.both (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 104 (.both (.dup 20 .one) (.add 60 (.both (.dup 72 .one) (.add 156 (.dup 96 .one))))))))) (.add 754 .one)))) (.both (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 38 (.both (.dup 11 .one) (.add 35 (.dup 55 .one))))))) (.both (.dup 27 (.add 26 (.both (.dup 36 .one) (.add 135 .one)))) (.both (.dup 18 (.add 125 (.dup 66 .one))) (.both (.dup 4 .one) (.add 63 (.dup 48 .one)))))) (.add 215 (.both (.dup 64 (.both (.dup 8 .one) (.add 40 (.both (.dup 128 .one) (.add 256 .one))))) (.add 27 (.both (.dup 18 (.add 117 (.both (.dup 126 .one) (.add 270 .one)))) (.both (.dup 225 (.add 72 (.dup 405 .one))) (.both (.dup 27 .one) (.add 162 (.both (.dup 32 (.add 235 .one)) (.dup 75 .one)))))))))))), (10, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) (.dup 28 .one)))) (.add 41 (.both (.dup 30 (.both (.dup 9 (.add 3 (.dup 51 .one))) (.both (.dup 8 .one) (.add 18 (.dup 10 .one))))) (.add 6 (.both (.dup 64 (.both (.dup 8 .one) (.add 16 .one))) (.add 15 (.both (.dup 4 (.add 77 .one)) (.both (.dup 18 .one) (.add 45 .one))))))))) (.add 159 (.both (.both (.dup 24 (.add 8 (.both (.dup 16 (.add 32 .one)) (.both (.dup 36 (.add 132 .one)) (.dup 88 .one))))) (.both (.dup 27 (.add 2 (.both (.dup 18 (.add 63 .one)) (.dup 126 .one)))) (.both (.dup 30 (.add 20 (.dup 140 .one))) (.both (.dup 15 .one) (.add 218 .one))))) (.add 224 (.both (.dup 48 (.both (.dup 16 .one) (.add 128 (.both (.dup 72 (.add 88 .one)) .one)))) (.add 21 (.both (.dup 54 (.add 45 (.both (.dup 36 .one) (.add 360 .one)))) (.both (.dup 60 (.add 15 (.dup 220 .one))) (.both (.dup 40 (.add 395 .one)) (.both (.dup 42 (.add 120 .one)) (.both (.dup 270 .one) (.add 540 .one)))))))))))))], addDigits 0x1000010000000000000800000000800280004400000000048000000000008009008800100000000000200040000000000000004009000000000000c01000000000080000010010004080000006512046474dd24210164100424d0520415511410c120000108708405900005244000000001a00800004000100100000040805000001000300148000804006000400000000200000000000000008800000000302000000000400004000000004020200000004400100000000040200000390a008000080000000002002000008000000000000000000080000000000000000000000001080000008a00a0008008d68b2cfffa3da4bba1e4991d2c67bb2e9793b41fddb0d7210e9184a83797a86a4a542365bb20209b842a2981a720cb28280a0a008a4a8bc99006a6831a80ab44825cbd881c0a269a3caf4023ab1238728024030000824a0452980ea0c00844500000414220882880a40420024860573011a95c120e03d76563d5d62f74df30d7d775b5ff75b778366ffb5974e37f30397da36a57e1f5d965c65037fcdde5c6cd7df39ffeff7fadfbef6ffbff3fffbbbffff7bebdfb7fdf7f7fffffbdb7ffb8dfee75ff7df7fffefedebffde6f9fffb7dbf3f8ff7feede3cffe35fff779febbeebefdffbf5f7ff6dbf99fdfef46777fbf6f0a6544f4dd262189749055b450df8635551490c5e0204508d08457d408402459c321032060a80015102a1d116183bab260e0080340190000028c18869140d003063340a080050c0666a89411088a5932e5839b8b2299de7603ebbb4bbf2d3aca8aeb45329fbfaaf78f7ba26bffbafb977dffefde9777feeeb7fda6dafeff770f3f0ff77cede6cf6eb7f7e779eeb7aebef9ddff5bfefaf3e97e576fce7f75ff4d0a6444745d2421096c1044b468128515551490c52020450c508457902005044882800a4160890090400010000000004280500880500030014804080400400040002040a081000800c2020020800000b11068a800801300209a0c40831840450008080b02c36006d128421a080842a08c88008a2b00800101000a592e00048012406000010214089082000886016c9101020060a600092c16e1a8109908814002a933120a22c89a820807a80827a07982aaa0a43c5d9f38228528a02fd7ff7a2a7fff74f50fdefec2ffdfbefadf78dfedbfdffffebdebf76f7f7bff7d7ed36efcfdcebffbfff6dbe938dfefeff7fee78addda3207e3d35e5e936fe2da0c64e8eaeef76e779ffbfad36e5beeaaf7ef6f20b496aeea5f53ff39e2034bdf0b3cc0df5abaef37b297b7bbdf3bb7db7fae1f6d9aeefdf7ffedf63f7971ffbf97feefb9ad0b9aae63989ebac083b95917a93e82dee54f3c59dfac22c528fdf7ffbdded37ffffdfc67ffffe6fffdf6cdfeff7f6fbf5ff7feffefffff7df7ef7deedfeffefdfdbf5f7ff6dbf99fdf6b46ff7db61b49c8880d80e340b41b61431321cd8368444a810662054e552b5b504d014285970aa190115080101900005930018028b040a0080102120800000818921140d2030e0300b480010c2780aa9210002b31265aa0251100024004357006a53006005c0802b004810008801219400808428180c0008800140000090802092a01008092c0e00801021000008208188611209201020220a600092407a0209039008300c0d4f4326b38435f54db6402cbed3069ebb3ebc69a1334bbd3ab5fa23bb4efcbeed6a32ed0bc088b296209088400080248c83000811098300148228388018213411280e8000b21b60b686011b2921100d0245cc9c85c1ea129908858c04b10110129186bc9806415a8c1a41e81081090268248537e0c2501470df4e124b4470500452510490f7448d4a0c040a2811d319163104208001b25d6452610516800480432034590067ca48b2492bd24828b921400011028288ac02834a001044a101000215c5104837e64f69df4f659fff77fb5b7cffffeed6dc76e35dd7465fe556dbee577174d74d641c01615ccc46d46974d56d44575dd65655d6f7c4676c056c57d755ff0c32600d75d7ad755d0000005fd00000003f8000038 312 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH26 : Grid := ⟨7, 1642, 0, (10, [0, 165, 495, 990, 1155]), [(6, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (5, (.both (.both (.dup 70 (.both (.dup 35 .one) (.add 175 .one))) (.add 385 (.dup 140 .one))) (.add 805 (.dup 280 .one)))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.dup 165 .one)))), (7, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one))))), (4, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0x10000000000000000000000000000000100000200000010400000100000000040002042001000006821808001000410414401010000001008010010010100120000050200210408409400088000700104e6003030000028210188203111181247320611922244302104c0200522094244e40048641350d8100243000180203119412e50a1051248274200005308f48080724fdce9864ba230805f30e3090402cd7108d4fec725b0a2bb3010d38b9424c3f716d94317d8f42336abb8d80018a354801590e18110931ddcac94281aa5ff16a8d4b0d3a7f9fb007ee7112acf31ed6279d26dd94f9ae6bbeeaf9acbbf31a88cb7ff3d79369ffbe5b8edee699d587b8a4eebb0d76d97efdf7ea3e278bd9cab2378ac8ee90118e5c2a2b79f73a6509b03fc8583a516eb42709abf667a65b2fa031cc71cb9b5f1cb25ba76d9fb67d5fb1f515b9054b69642b4c003e27beda4f049148449d1922bdd08b09ec275a9b8ff9775b20914ea063017a719d8e1a27078903e172144e440836c0436722787105dd59ff8d5663a00c9232636182e22f92697461682a5a3c3d38e030012ca9769ee6550324b757620dd94c54070a615589d4731e701611ab0fc3623b40ace3d320b7d0d56055f1071501b1dd713011c614067bd771e65722bd61fa06b2a035e5cfbb970f7ef2a0a7276b7a99016c42461239109ad463a78d7530e61ce9705f20c46ef77af8d4ed2cd3e0e617288210207b0353a1c0440821b654520904e7be966827002c41149e441c74635e6942af92d223f2f13570e8dc32f00671e3d324b2483fd284b787e924c14b8b8da57b99b6a0fd88cbcd879f1174f6c30544761f68e8e6c6aba36ac84361eac4fc7a7dbc624d65c0aaafc3ee97cd699ac09b9fbd62f59fec6a3b6b2e11c2be67f23ff7dfee839fb72f236dbee5602be4a47b3e79fbaeabfef730e5e46bf06eae753ecb86ada3fab4fa9365de8665e6ef79d2ad5ee16bf2f2bc23acfbffcaee5f7b7fdf5b6ffe2edef9bfcefe7fe1fdf378f687be7aaffff8eff2ffe79ffaef36edffccfedf8ffdfaa5d3b7fdfe3bcff7facfefb39cfddf649fff35bffffcfefeedffbffdfb77ffbee8f3fffbb7fdf7ddfcffb93dfefff6deeff7ffedfffefffeffbffefc7a9ffefbebffdffffffefdfffeafdfdcffff3f3deffdbff3ffddfffeeff9ddbcffe9fefb6bfd7bfd3ffdffffdffbc7fffffee4fffbbdfc67dfff7fd766bfff7edfdfbdeff7fcda7ffeffafefff7fef7bfeeafdaefff6ff8ff2ffff9feeffeffb3dbf6efbedf7ebbef8e7fffffdeef0ffbebbeffedeffbfffffdecafbcadfbfa7bbaf9ffdef2bbdfdff96af3febfffffa6ff0b9bee9fdfef3f7fffeb3dbbfbfdffbfadfbfefe7bfbeeffaffffcbefffefeebffadfe79efffffefefdffb7ef7e3ae5fefbf9ff9dfbdf3ff9fafefbafcdeeefbefdbdbfffefbf57ffffdfefef7ff7effdfff679f6ce97ffbe21f3d2bbefffebbefffb7d9ee9efffefffadf67c0babe3bfffebe37ab7f6c9e7faef7fefab7ffbffde8bfe9eeffeefbeff7febfffeaeffbb6ff0f96ffeae96f5eaf6eefeff2eeafebafedbffbabf87aff7f3b2ebe7faefabfebb4bfebadea7abfe6fbeebeffeabbd67df9b3cbeefba5fb9cabefdaafacce9bb3efba0ecb3f9f8f271fefdfdf0b9efd6fbf9fabfca6e9a7bf9eefb4f7abf93e7ed3becefbb5ffaeec4efbea5e6aeb2ebeebffb3e7f79eafef0a7fb7eefbfcff3bb2f6ab01f6bfefde7ffdfefe3a7a9dcbf3fd2abbecef7bdb9feffbfeeaf4bfaee3f62bfbefeebf7f9feffbe2f3ffbcffeefeabe7d78f9edbb2cfdcfd6b1bcf6efa8efbff6fee77ebca77c7deeedf95fef7f7ebfad6e2fbfdfe7eb76fbbc4af6ffaadcf8ddebbae95fd9f4e6b3ff7dfafdaf79edeb78fcdd6a7f75ffefcffff7fedbfebbd3faf3757ef79e3bffefe7e7ebfbf6fefd3ffff9b8ffff7dfdfafa6fbcfbba836fd0fbf26e5d74fbe4f271bfb1f820bf2e98cfdc73f7d471ed46731ff2897fc3ff64df7d53cd5ad6cd5f743f5de1175efcfaf971715ff45dfd7077ceff76f79bedf5feff6f2453ed8f6ff1a9df4bb75c3e19325c726f4f5a67b5b9e96e6d011c3a8a2dc2b1776bff5fd77ae3f2bca9aca172afabc9a3d528a9d1ea9fdf42dbd083b29ddc2925136ed6659ea374ae4d52aa1a079f349ff478ca6c7e069d732b8d3a3f14da8862517385d0c4178253a4a530c915904504d26bd410319da0e60808fa962c322910080ca0136210c984eb6429a01003014da101182c42061173874011c50cf1551172010017248645e1031906970413120c86476113034400821b34960c4413c9153600149034000064103000061100002 1356 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL16 : Grid := ⟨5, 1371, 0, (12, [0, 143, 286, 429, 572, 715, 858, 1001]), [(0, (.both (.dup 33 (.both (.both (.dup 66 (.both (.dup 22 .one) (.add 154 .one))) (.add 11 .one)) (.add 264 (.both (.dup 363 (.add 22 (.dup 495 .one))) (.both (.dup 77 .one) (.add 187 (.dup 429 .one))))))) (.add 77 (.both (.dup 66 (.both (.dup 440 (.dup 462 .one)) (.add 616 .one))) (.add 88 (.dup 220 (.both (.dup 44 .one) (.add 704 .one)))))))), (5, (.both (.dup 27 (.add 4 (.both (.both (.dup 6 (.add 16 .one)) .one) (.add 157 (.both (.dup 63 .one) (.add 126 .one)))))) (.both (.both (.dup 5 (.both (.dup 1 .one) (.add 24 (.dup 75 .one)))) (.add 3 (.both (.dup 200 (.add 12 (.both (.dup 40 .one) (.add 184 .one)))) (.both (.dup 11 (.dup 66 .one)) (.add 10 (.both (.dup 189 (.add 21 (.dup 301 .one))) (.dup 161 .one))))))) (.add 767 .one)))), (3, (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 30 .one))))) (.both (.dup 3 .one) (.add 63 (.both (.dup 20 .one) (.add 56 (.both (.dup 42 .one) (.add 90 (.dup 168 .one))))))))) (.add 4 (.both (.dup 144 (.add 11 (.both (.dup 80 (.dup 96 .one)) (.add 29 (.both (.dup 35 .one) (.add 135 (.both (.dup 72 (.add 108 .one)) .one))))))) (.both (.dup 100 (.both (.dup 5 (.add 30 .one)) (.both (.dup 23 .one) (.add 315 .one)))) (.add 22 (.both (.dup 171 (.add 45 (.both (.dup 9 .one) (.add 243 (.dup 90 .one))))) (.both (.dup 5 .one) (.add 29 (.both (.dup 7 .one) (.add 214 (.both (.dup 10 .one) (.add 178 (.both (.dup 48 (.add 64 .one)) .one))))))))))))) (.add 719 (.both (.dup 256 (.add 48 (.dup 96 .one))) (.both (.dup 36 .one) (.add 120 .one)))))), (2, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 16 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 49 (.both (.dup 11 (.add 14 .one)) (.both (.dup 30 (.add 40 .one)) .one)))))) (.add 4 (.both (.dup 7 (.add 20 (.both (.dup 3 .one) (.add 80 (.dup 23 .one))))) (.both (.dup 35 (.dup 40 .one)) (.add 1 (.both (.dup 8 (.add 94 .one)) (.both (.dup 10 .one) (.add 21 (.dup 36 .one))))))))) (.add 149 (.both (.dup 12 (.dup 18 .one)) (.add 10 (.both (.dup 14 (.add 15 .one)) .one))))) (.add 191 (.both (.both (.dup 16 (.add 8 (.both (.dup 24 .one) (.add 120 (.both (.dup 48 (.add 64 .one)) .one))))) (.both (.dup 27 (.add 33 (.both (.dup 63 .one) (.add 153 .one)))) (.both (.dup 24 (.add 64 (.dup 44 .one))) (.both (.dup 6 (.add 288 .one)) (.both (.dup 18 .one) (.add 51 (.both (.dup 100 (.add 107 .one)) .one))))))) (.add 320 (.both (.dup 48 (.both (.dup 72 (.add 88 .one)) (.both (.dup 192 (.add 448 .one)) .one))) (.add 13 (.both (.dup 160 (.add 15 (.both (.dup 100 .one) (.add 580 .one)))) (.both (.dup 405 (.add 42 (.both (.dup 108 .one) (.add 243 .one)))) (.both (.dup 51 .one) (.add 105 (.both (.dup 126 .one) (.add 266 (.dup 154 .one))))))))))))))], subDigits 0x2 13208 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH25 : Grid := ⟨7, 1667, 0, (10, [0, 165, 495, 990, 1155]), [(6, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.both (.dup 165 .one) (.add 385 .one))))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (4, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one)))), (5, (.both (.both (.dup 80 (.add 35 (.both (.dup 20 .one) (.add 40 (.both (.dup 160 .one) (.add 400 .one)))))) (.both (.dup 5 (.both (.dup 10 .one) (.add 25 .one))) (.add 65 (.both (.dup 140 (.dup 210 .one)) (.add 35 .one))))) (.add 835 (.both (.dup 120 .one) (.add 280 .one))))), (7, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 64 (.add 158 (.dup 96 .one))) (.both (.dup 5 .one) (.add 33 (.both (.dup 35 .one) (.add 105 (.dup 140 .one))))))))) (.add 447 (.both (.dup 80 (.add 112 .one)) .one))) (.add 895 (.both (.dup 224 .one) (.add 384 .one)))))], addDigits 0x10000000000000000000000000000000100200000000000000000001000000000002020000200008010000020001000010000a080080000000002080110080880282800c802000008108840c00006b80048302100400020001000204008090043009b249000818010c8434802188042a87181cd8072a0001a04428088041920791047ca0f2080692e40a2182a5590829c0b3a00592d4200e3c1a386201a228002b2aeab412760b10942c8bf0c058c4d42093bd1da887efd426324155d6a8d13dde76641f4dfd92fc4f3e153fe716b7b4c0ccd930eec7d406bb025eb2693f943bfd1e5db24d7461abe8fd7087e77b858db1b2b13f44ebfcde3f43f9b5dbdd6d962e5e53fdf3cddd3fdd3f7edff837dda9b81f75aef1e63c8f6fbbc975faf4ad73c2c099c50dc05ce977c47877efce7dd2edc605135ee6373d79359a7fb55fabcf9ebb0ceaa074bd3adbda6edf63efa5f91b297cafc3b43d67c863b95f571bf16afc83a5f5509f7a5fba9db07a6af9c2cafe762497caf7a94e017c3003372dfacaa7f5ea88dfb0a8991a85f0eb5c0ff9fcec1fc7dae4ff83cdc19fa8d199c83b2cc21d39a0e301b3d683ac8dcb604a9ba8d734b31d00acfa0cd0a9accb892fd92beeebfbba8fb6d9d2ec60b7e732f9c81f1af33eb6f7edb78cca4db6463b600a267a33eef965a3d36ebabe7ecefabea2b16d736979a26a9ed05c8153dbfae8e190f1d44ffe8a02cc0d56e10c4b96efde106fdb3a1edf3fbce6f3f699e44a1f1f9000d25636367964134002c4c2be3842a280225e8c4c22620f7455210749d0ee6329f683a8ea4ce97aac2ea7e235b163e47e18e7afb6d5e89a66b0e952ea68cc1f13ae0e9f7c74fca176c8075fcfe2e772b8fd0364e17bedcf4a5d3cf63d12ffec2d5c6bfc9fff928f2b76348824ccdb77c4e3aeffb3ee6f777868a4afe3feeff647e36efcbc87937fdf726f6682f36e707d5f24feb748ede75df43d3fb2ffcf3cbce36bf22a7e9b0ff6f7fe7bffe97668adfef568bfff17f7ffff7f8bbe66ab7ff7e7fdbcef6ce67efc775fbef77fef9fc3f9e9e677ffe3ffa3dbe7ffff729ffafdddafbadf5aedbdfd7efffffd7fffbdfffb69dff6befedfffe7ffeff7ef775affffefcfffeebf7ffbffe75def9fdffb7fff7efcef3ffbafefdf6efbfbdf7ffedb3baf6bef74bebfa77bee7efff7af7b73dfffbedf7afdfffdfafefeffffe73e7ffffd7e6efcff9ebbfb8ffffffbfffffefe4e3feefeddb6f5fdd5ffeeff3f77ffebe7feffffcefbeffffefffdbffe7bf77befffffffeefefffdbf3ffffedaffe7feff3ff6fdff6feff7fefeffefd8f1d7ff7ffe3fffefbef7bf9fffb8fffdff7b7ffbcfe7fffb92dfeeb3faeffdf6ef6bf7fffeffe77efeffbf7eff76f77fbfffddbfe7ffcbfe5ffffb7bfebfbdfdffdfafffffe7fed6fbeefeffcebff7ffbfffff9feffdbfff39f3fbbeebfefff7fffefffeffbfbbffee71c7efeffbffffbafbfffffbb6feb74ffffeff3bfde57e9fffbfff3fbffafff7ffbffeea3dfefbff9ffffbbffff783dffe77bffdecfdf7ffbf7ffff8f5fffbafdfefffffdf8bf6befb5fdbd6ffefffe7afe7f7ff9efbdb2a9ffab4bf7ffaffff9fbe0abffffc7fffcadf7fffebffb777fbfadfdffeffb5b3feff3fbffffde6faeff919be1fff7b3faff6bdfbc3affeeffa9fe7fb7e53aeffaceadfbdbffffff6bfddffbf5bfff8fabd42edbff7aafefeffffbffffbfffceffffef59afbfe77feffbffed7e69fed3efebfc7bb6ebf9a66ffffeacedddffbfadd79bbdeffb9bfaee7a8ceeb7fffffe7feaffffaffff8bff9fb7f7ccf1fdaedfff9fbeca87dfdfef8aafc87ff9df77f5eff7fd74fffbf7deff7bdbf1febf9a7fd7bfbecff3bdfebfdbfff1f3fbcee7ff7cef9f67fbef3fef3efeb2be8dafd79ff3ffdff68fe5efeeb9ffafdfe7bfdadffeeff7bffe7fee9f76fff7fbbeffbff6efffb6edbffcfea7fffef53aaf777f9f6fedf9efeffffefabd7fd7afbd9f4fe8ffaca8d6fedf37ffefbceee9ac6df7fafdaf6e7abaaffcbfafeeeebdfaffdf8efbee7acffbf7feffefafee3ebabffbd8baff9bfefdcfbbe773abeef8f6d3feaffffd3fea9b6af6ebeffb3a97fb66fbeabbe7899eabbbe1bbeaf3b6e77faefafcb73ba3aec7b22c72bcf0be55aebb8eaf87ee7ea3452cce2ed7633a79bbcb1112a5fba4f82e77c38c02be334fff2d38ead7eeb800b799aaa1eb7279aefe2c92badb77699fd60dcf301f14e93c2558816e253262bb3e89ae5008462b5c81a08f817231221d2e0af8068040ef00099060822212aa8e1be690a401bae910bcca812e022ea8812b00017ab82e101111089ae080b00089908418ca0388008b40848000809c00400018808001a4202010080000080002108020000208003099200020002001024080aa0408e1101e8903ae01042042b300208400201002828000100001088900029010000024881011c000280001600a2080280022008160890208a401000282a004008020020020800008 688 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH33 : Grid := ⟨12, 1505, 0, (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 223, 255, 279, 319, 559, 639, 895, 1119, 1279]), [(10, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (12, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (1, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 594 .one))))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 .one))) (.add 825 .one))), (11, (.both (.dup 231 (.both (.dup 77 .one) (.add 154 .one))) (.add 539 (.both (.dup 462 (.add 77 (.both (.dup 77 .one) (.add 231 .one)))) .one)))), (4, (.both (.both (.both (.dup 56 (.add 7 (.both (.dup 42 .one) (.add 210 .one)))) (.both (.dup 28 .one) (.add 133 .one))) (.add 441 (.dup 112 .one))) (.add 889 (.dup 224 .one))))], addDigits 0x40083123204488001200404029090424c0909b1222204c4839070084d0980042224048080504a4d4828142424c68382500a4008a13406e4549892324b4549a93626e4d49b83504e4d08a03424e054895262404d09a13002e484899222484889812086049c8100524844882134a2c414820262004988900424105491d07846494129028024448090406a0048a01406945c92501a4a4928291422a4108bd3726f4dc8b5342280dc8b937a044569ad36008498925072684989a11006845c03924a4e4988903602e09e82d2720f4509b02426d09e8b520a4e41212116a6841888d3324c0cc921332894c48a907a2e49c9a907a694908b91504e4d49ad1522e4dc8b927a4f4868ad2726941c9a80126e4d29b91626c0d80b934a2648c8a53426c0dc9b527a444501a1120284529a904a4a49ab814606d1c093511a4d4969011506048202506a4741819c050c805aba510a2f45c0b9340064520014720b1549a90620941692013a4e0da9a816a4b1d48b91724b4de93536a694dc9b127a4a4929b13626c45c9b826a4909c9381020c0d413d35a4d4888a1360e80deb250426749c91550aac00a23936a2a09e9982726b112aa5702ae0dc8197328e192ba964a2e59a9b837a48498aa1112af5d48b935a2c51a88963a2641e9b93522d0d099935a4f496839342684d81b93726d48c92534aec05c9b917a4d4921b924acc4d093901a2948a9255206c1dc23544acd4c6831178a00c220916a2751493c3526f4da22555ace55c3316628445c92d512af45cb2d17249452b29152ee5541bd052095d8bb15704d48e13d078680509b937a4f4d29b50622d4d893027a0f40a91516a4d5d8a25262a94888ad26aaa1909a84720841281037a0e1de83864aac59c89d46a6e112ba5262a9404ab9252ee49693544a2f5dc3397606f4862b535aaa41e8b927a2e41a8a12622749c83d2520b4d09983726e49c93124a284980b12726b40e90106a6c5181b06684f55293d11a0c0d08a1262894889191504d044315148a8452231008ac41011544a05544b3d03ac955e335348e855e039730e741ca05502c750613d1320245a9305480b15692d522494182210724801e9340626a05a9b8342074d883d1620d4d8a300724d49780504e214883a00306f11a92c06a4a1189a01420150a83403a000d822824aa959a8bd47a221988a446288442899658e64869bd46a891d02ac6722c486a34400a059c88162a0e49a9a06422f0900bd22a0b452811760a408f0070182d40a8b10604e05792d10a0c0541307404e5d0a11312c84903b10306c41a905040ef54c33114a84402a0100a4d1 7644 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH29 : Grid := ⟨6, 1803, 0, (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), [(5, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (6, (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 120 (.dup 140 .one)) (.add 50 (.both (.dup 10 .one) (.add 250 .one)))))) (.add 555 (.dup 80 .one)))), (1, (.both (.dup 20 (.add 5 (.both (.both (.dup 10 (.dup 50 .one)) (.add 5 .one)) (.add 110 (.dup 40 .one))))) (.both (.both (.dup 40 (.both (.dup 80 (.add 235 .one)) .one)) (.add 100 (.dup 105 (.dup 210 .one)))) (.add 475 (.both (.dup 160 (.both (.dup 80 .one) (.add 480 .one))) (.add 150 (.both (.dup 180 (.add 630 .one)) (.dup 210 .one)))))))), (4, (.both (.dup 7 (.both (.both (.dup 14 .one) (.add 28 .one)) (.add 98 .one))) (.add 49 (.both (.both (.dup 56 (.add 28 (.both (.dup 84 .one) (.add 196 .one)))) (.both (.dup 14 .one) (.add 154 .one))) (.add 364 (.dup 28 .one)))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 5 .one) (.add 33 (.both (.dup 20 (.add 105 .one)) (.dup 35 .one))))))) (.add 223 (.both (.dup 24 (.add 32 .one)) (.dup 96 .one)))) (.add 447 (.dup 112 .one))))], subDigits 0x2148930001802404480014210a2a62a04890004c3a84a4b204a328fb4bb4c9e9e6feffeb1fcbfc96bb29cb7be66fefafa6bf7e4f7ddedeff2efbffffff7fffbc7fbfafdff67f7cfdfff5aebeefffffeb37effebffffff9ffeef7f6ffffdfeffffdffafffff7fffffefbeffffffffffffefffffffffff9fffffbffffefaffffffffefbfffffffffbffffffffffffeffffefffffffffefffffffbfffffffffffffffffffffbffbffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff8 12616 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000000000000000020100000000000000000000000000000000000080000000082000000000002000000000000200000001000000200a00920020004020a80008801100020108800020050d220022080a313090030006902483880a0a082580910c89590803899b9289a2122d48b62a6a9a21fc88a1828828b2a28dbab6d319262e8f17eec7db1b3e1edbefbfe3fef77f78f5f864f3f7bb2deffbd6efb3ff7ff5e7afeedb8f69bffb77deffabfeb3ff3efffffb9ffdbbfbef9affff7af3f3f7ffeffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH30 : Grid := ⟨8, 1507, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 286, 297, 319, 385, 429, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979, 1144, 1177, 1309]), [(8, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 .one))) (.add 935 (.both (.dup 165 .one) (.add 330 .one))))), (4, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (1, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 .one))), (3, (.both (.dup 30 (.both (.dup 10 .one) (.add 100 .one))) (.add 5 (.both (.both (.dup 60 (.both (.dup 20 .one) (.add 200 .one))) (.add 305 (.dup 90 .one))) (.add 620 (.both (.dup 135 (.add 180 .one)) .one)))))), (0, (.both (.both (.both (.dup 7 (.both (.dup 14 .one) (.add 49 .one))) (.add 35 (.dup 42 .one))) (.add 119 (.both (.dup 378 (.both (.dup 63 .one) (.add 252 .one))) (.add 42 (.dup 84 .one))))) (.add 1127 .one))), (2, (.both (.both (.both (.dup 12 (.both (.dup 4 .one) (.add 28 .one))) (.add 8 .one)) (.add 52 (.both (.dup 36 (.dup 72 .one)) (.add 16 (.both (.dup 60 (.add 140 .one)) .one))))) (.add 376 (.dup 252 .one))))], subDigits 0x90439fadf824d7dfd792792ff24b7c56ff3cb2cf0d8b7f05d65b7f1beff4924f65d56b371f59fff7c7e7fbfdbf9efbecf6fde5b7ff7dfecb7dff7ffebbe92ffeed6fa2fbfffef9f5ffff6fd7f97fdfffadbfffefbfdfe7bfeff7d77fe7f7ddadf6ffffffdf3ebfffbe9f5fffbbebf7f7fffdf7fffeffffefffeffedffba7f7fdffffebf7ff7f7dd7ebffff78befeffffbffbf5fbffecffef7fdfd9b7beffffff7f7ffffbefbeddffbfcffdbbfbe5fbddfffefffdbffffdffffffffffa7f7dfffffffffbfffeffffb7ffefdfeffffbff7ffffdfdfefff7ffffffbbfffffeffbfdffdffffdffff7efbfffebfefeffbff7fffffbfffffffbfff7ededffff7fffffffffffbdbeffffff7f7fffdffffffffffbfffffeffbfbeffffffdfeff7dffffffffffffffff6efeff7f7ffffffffffffffbfdfefbfff7ffffbfffefbfdfdfffffedffffffbfff7fbfffffffffffbfffefbffffff6fbfffffffffffffffffffdfffffff7fbffffffffffffffffffefbeffffffffffffffffbffbfffffffdb7ffffffff7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffc 10764 0x40000000000000000000000000000000000008000001000000000000000000000000000000000000000000000000000001000020000000000000000000000000000200000000000000000000800040100000000000000000400000040000000000002000008000000002000000000000000200000000000001000000001000000000000000010008000000000000201002000000010000040240000202040000200001000841002000040400041001449002004021000240008040006080211864200a4020446000020202c35430d02802108ce005088800a024040506a38c81d00004188948c0208c5840257a4824c44c0480c0431214051aa86c046c3036914984304906031d0f8944284a0eaa0203000e4de00e41a05fec01c58124800948860a4170e6c95190fc888008441a612d20ade95c9c28748828a88410300804d60b2c9c802a381fc5a4190c93cc25a593adaf938f8ec31415108f9651489e9371a0b145c78b9b966309bef38476b37d9ae05ab3a9e2aab85d3fc9f8575f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL15 : Grid := ⟨7, 1371, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 19, 27, 31, 34, 53, 59, 74, 80, 83, 104, 107, 134, 167, 174, 179, 188, 191, 199, 223, 224, 239, 242, 251, 269, 287, 314, 323, 349, 359, 377, 383, 399, 404, 431, 449, 479, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (1, (.both (.dup 44 (.both (.dup 22 (.both (.dup 11 .one) (.add 99 .one))) (.add 209 (.both (.dup 11 .one) (.add 88 (.dup 88 .one)))))) (.add 88 (.both (.dup 165 (.add 66 (.both (.dup 132 .one) (.add 330 .one)))) (.both (.dup 99 .one) (.add 286 (.dup 143 .one))))))), (7, (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 44 (.add 2 (.both (.dup 24 .one) (.add 84 .one)))) (.both (.dup 18 .one) (.add 40 (.dup 58 .one))))))) (.add 8 (.both (.dup 120 (.add 6 (.both (.dup 75 (.dup 90 .one)) (.add 27 (.both (.dup 6 .one) (.add 118 .one)))))) (.both (.dup 45 (.add 9 (.both (.dup 12 .one) (.add 63 (.dup 399 .one))))) (.both (.dup 64 (.add 55 (.both (.dup 128 (.add 192 .one)) .one))) (.both (.dup 35 (.add 26 (.dup 154 .one))) (.both (.dup 20 (.add 391 .one)) (.both (.dup 28 (.add 341 .one)) (.both (.dup 36 .one) (.add 166 (.dup 65 .one))))))))))) (.add 639 (.both (.both (.dup 8 .one) (.add 35 (.both (.dup 20 (.add 25 .one)) (.dup 125 .one)))) (.add 170 (.both (.dup 30 .one) (.add 86 (.both (.dup 64 .one) (.add 154 (.dup 70 .one)))))))))), (4, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.dup 5 .one)))) (.add 11 (.both (.dup 2 (.add 4 .one)) .one))) (.add 19 (.both (.dup 3 (.add 1 (.both (.dup 5 (.add 6 .one)) (.dup 21 .one)))) (.both (.dup 20 (.both (.dup 8 .one) (.add 16 .one))) (.add 34 .one))))) (.add 59 (.both (.both (.dup 56 (.add 4 (.both (.dup 2 (.add 6 .one)) (.dup 20 .one)))) (.both (.dup 1 (.add 20 .one)) (.both (.dup 3 .one) (.add 45 (.both (.dup 7 .one) (.add 30 .one)))))) (.add 102 (.both (.dup 81 (.both (.dup 27 .one) (.add 243 .one))) (.add 30 (.both (.dup 24 (.dup 64 .one)) (.add 18 (.both (.dup 12 (.add 30 .one)) (.both (.dup 14 .one) (.add 105 (.dup 45 .one)))))))))))))], subDigits 0x400000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000010080400000000000000000000000000000000000000002492492492492492492492492492492492092492092492492492492492492492492492492492492492492492482412092492492492492492492492492492492492092490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000020800000000000000000000000000000000000000010080400000000000820000000000000800000001000006db6db6db6db6dbfdbefbedbedbefb6ff6ffffbfff6fbfddf7bfffefbfdbedbfffeffe5f7dbedfffbffbefbedbeffeffefffffefff79ffbfffefbffbf7fffbfffefff7f000000000000000000010492492492592492492492492490412492492492492492492492492d96db2db0cb2c92cb6cb6cb6db6cb6d30db2db6db2db2d36db0db6cb6d369249249249249240241040241201009009000000009040220840001040240240001001a0824120004004104124100100100000100086004000104004080004000100080db6db6db6db6db6db6da69249249248249649249649a49269a49249249249249249249a4924020004006104125108140100000100086004000104004080006000140080ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff6db6db6db6db6dbfdbefbedbedbefb7ff6bfffbfbf67bfddf7bfffefbfdbedbfffeffedf7dbfdfffbffbefbedaef7ebfefffffefff79ffbfffffbffbf7fffbfffefff7f9249249249249240241040241201009009000000009040220840001040240240001001a08241200040041041241001001000001000860040001040040800040001000809249249249249240241041241241049009400040409840220840001040241240001001208241200040041041251081401000001000860040000040040800040001400806db6db6db6db6dbfdbefbfdbedfeff6ff6ffffffff6fbfddf7bfffefbfdbfdbfffeffe5f7dbedfffbffbefbedbeffeffefffffefff79ffbfffefbffbf7fffbfffefff7f6db6db6db6db6dbfdbefbedbedbefb6ff6bfffbfbf6fbfddf7bfffefbfdbedbfffeffedf7ffffffffffffffffeff7fbfffffffffff7dfffffffffffff7fffffffefffff9249249249249240241041241241049009000040009040220840001040241240001001a0824120004006104124100100100000100086004000104004080006000140081 4860 0x40000040000000000000000000000000000000000000000000000001008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000040080002080000000000000000000000000000000000000001008040000000000082000000000000080000000140000492492492492492d92ca28008008200240249209240209049209248209008009248248041000000000020000000000000000000000000000000000000000020000400002492492492492492492596db6db6db6db69b6db69b6db6db6db6db6db6db6db6db6db6db6ffffffffffffffffeff7fc0000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH21 : Grid := ⟨8, 1512, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979]), [(8, (.both (.dup 352 (.dup 176 .one)) (.add 704 .one))), (1, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (4, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.dup 189 .one)))), (0, (.both (.dup 48 (.both (.dup 16 .one) (.add 160 .one))) (.add 496 (.dup 144 .one)))), (3, (.both (.both (.dup 21 (.add 7 (.both (.dup 7 .one) (.add 91 (.dup 84 .one))))) (.both (.dup 63 (.both (.dup 252 (.add 308 .one)) .one)) (.add 56 .one))) (.add 938 (.dup 189 .one)))), (5, (.both (.both (.both (.dup 6 (.both (.dup 3 (.add 2 (.dup 15 .one))) (.both (.dup 1 .one) (.add 35 (.dup 126 .one))))) (.add 3 (.both (.dup 54 (.add 50 (.both (.dup 18 .one) (.add 135 (.dup 135 .one))))) (.both (.dup 3 (.add 77 .one)) (.both (.dup 7 (.add 52 .one)) (.both (.dup 10 .one) (.add 24 (.both (.dup 36 (.add 188 .one)) .one)))))))) (.add 485 (.both (.dup 18 .one) (.add 81 (.both (.dup 81 .one) (.add 189 .one)))))) (.add 971 (.dup 162 .one))))], addDigits 0x22da6bb7f67aaeb76dfef3efb2dbea64ffefafdb6fffff6fbe9aefe6ebfffcfbefbefeefbeeaebbefafdf69b7beebbebfaffefffffefffefe9f2fbefbebf7fffffebaefafffffbefbedbefeffefebf9befbffffbfffefbbfffeffffffffefffbbebfffaefbeffffbfffeffefefffffffffffbffffff7ffffffffffffffffeffbfffffeffbffbffefffffffffffffbffffffffbfffffffffffffffffffffeffffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffbffffffeffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffeffffffbffffffffffffffefffffffffffffffffffffffffffffffffeffffffeffffffffffefffffffffffffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffbffffbefffffefffdfffffffffbffffeffffffbeefffffffffffffffefbfffffffeffffffffffffffffffffffffffffbffffffffffffffffeffffffbfeffffffbfdffffffffffffffffffffffbffefffffefffefffffdbffffefbffffffff7ffffffffeffffbffff7fffffefbfffefeffffd3ffeffaffffbfdf3ffefdfdfffffd9fffefdffffefffffeffffeed7effffffdf7dffeffffbffedafffffefff7beff7ff2faaebffbfffffbffbbdbfff63fefbbfb6cfefeefffdff7ffebffbefbfbf65bfddffdffe7ffffbefbaffeebfdfbfb6cbefbefb7fb68feff6eff7f7f7fcb6ffeedfff67fbffbeff7fbddedbefdeca7f9ee8 4180 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL31 : Grid := ⟨6, 1116, 0, (10, [0, 143, 286, 429, 572, 715, 858, 1001]), [(1, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 27 .one))) (.add 19 (.both (.dup 8 (.add 20 (.dup 32 .one))) (.both (.dup 15 .one) (.add 43 (.dup 18 .one)))))) (.add 104 (.dup 7 .one))) (.add 127 (.both (.both (.dup 64 (.add 32 (.both (.dup 40 (.add 56 .one)) .one))) (.both (.dup 12 (.dup 196 .one)) (.add 250 (.dup 70 .one)))) (.add 352 (.both (.dup 384 (.both (.dup 32 .one) (.add 160 .one))) (.add 80 (.both (.dup 7 .one) (.add 16 (.both (.dup 72 .one) (.add 192 (.dup 177 .one)))))))))))), (3, (.both (.dup 12 (.add 1 (.both (.both (.dup 1 .one) (.add 7 .one)) (.add 40 (.both (.dup 21 .one) (.add 42 .one)))))) (.both (.both (.dup 144 (.add 5 (.both (.dup 27 (.add 75 .one)) (.dup 39 .one)))) (.both (.dup 2 (.add 4 (.dup 20 .one))) (.both (.dup 23 (.add 11 (.dup 100 .one))) .one))) (.add 299 (.both (.dup 24 (.dup 60 .one)) (.add 15 (.both (.dup 27 (.add 63 .one)) (.dup 35 .one)))))))), (0, (.both (.both (.dup 18 (.add 1 (.both (.dup 1 (.both (.dup 3 (.add 4 .one)) .one)) (.add 10 (.both (.dup 6 (.dup 132 .one)) (.add 2 (.both (.dup 31 .one) (.add 76 .one)))))))) (.both (.dup 80 (.both (.dup 3 .one) (.add 47 (.both (.dup 12 .one) (.add 32 (.dup 20 .one)))))) (.add 4 (.both (.dup 70 (.dup 100 .one)) (.add 45 (.both (.dup 4 .one) (.add 20 (.both (.dup 23 (.add 42 .one)) .one)))))))) (.add 188 (.both (.both (.dup 16 (.add 11 (.both (.dup 24 .one) (.add 184 (.dup 48 .one))))) (.both (.dup 135 (.both (.dup 54 .one) (.add 126 .one))) (.add 3 (.both (.dup 55 (.add 33 (.dup 125 .one))) (.both (.dup 36 (.add 108 .one)) (.both (.dup 64 .one) (.add 228 .one))))))) (.add 297 (.both (.dup 144 (.both (.dup 18 .one) (.add 90 (.dup 180 .one)))) (.add 26 (.both (.dup 32 (.add 128 (.both (.dup 96 (.add 128 .one)) .one))) (.both (.dup 150 (.add 13 (.dup 285 .one))) (.both (.dup 7 (.add 48 .one)) (.both (.dup 105 (.add 328 .one)) (.dup 188 .one)))))))))))), (6, (.both (.both (.both (.dup 6 (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.dup 12 .one)))) (.add 4 (.dup 22 .one))) (.add 27 (.both (.dup 28 (.both (.dup 1 (.add 7 .one)) (.both (.dup 4 .one) (.add 14 .one)))) (.add 12 (.both (.dup 3 (.add 5 (.dup 36 .one))) (.both (.dup 8 (.add 32 .one)) (.dup 14 .one))))))) (.add 89 (.both (.both (.dup 18 (.both (.dup 30 (.add 72 .one)) (.dup 36 .one))) (.add 15 (.both (.dup 7 (.dup 23 .one)) (.add 15 (.both (.dup 8 (.add 40 .one)) (.both (.dup 20 .one) (.add 69 (.dup 27 .one)))))))) (.add 150 (.both (.dup 27 (.add 3 (.both (.dup 45 .one) (.add 135 (.dup 162 .one))))) (.both (.dup 12 (.add 84 (.dup 96 .one))) (.both (.dup 40 .one) (.add 80 (.both (.dup 64 .one) (.add 128 (.dup 192 .one))))))))))))], subDigits 0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000001 9612 0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH22 : Grid := ⟨8, 1512, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 583, 605, 649, 682, 759, 781, 880, 913, 979]), [(8, (.both (.dup 352 (.dup 176 .one)) (.add 704 .one))), (1, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (4, (.both (.both (.dup 162 (.both (.dup 27 .one) (.add 81 (.dup 270 .one)))) (.add 108 .one)) (.add 729 (.both (.dup 189 .one) (.add 324 .one))))), (0, (.both (.dup 48 (.both (.dup 16 .one) (.add 160 .one))) (.add 496 (.dup 144 .one)))), (2, (.both (.both (.dup 7 (.both (.dup 28 .one) (.add 56 .one))) (.add 14 (.both (.dup 189 (.both (.dup 63 (.add 105 .one)) .one)) (.add 84 .one)))) (.add 560 (.both (.dup 63 .one) (.add 378 .one))))), (5, (.both (.both (.both (.dup 6 (.both (.dup 3 (.add 2 (.dup 15 .one))) (.dup 1 .one))) (.add 3 (.both (.dup 8 (.add 24 .one)) (.dup 10 .one)))) (.add 41 (.both (.dup 54 (.add 12 (.both (.dup 18 .one) (.add 108 (.both (.dup 27 .one) (.add 162 .one)))))) (.both (.dup 3 (.add 39 .one)) (.both (.dup 7 (.add 14 .one)) (.both (.dup 84 (.add 126 .one)) .one)))))) (.add 485 (.both (.both (.dup 18 .one) (.add 81 .one)) (.add 162 (.both (.dup 108 .one) (.add 324 .one)))))))], addDigits 0xed34cfdfffb6ddbedeff7effe1e6fad5bddf7bfbdf8fecf76dfedbfffdbb7feff1effcfe7ff7bfdfffbfdfbefe7bbfdfff6ffffbfffffd2fdfdfe7f7ffffffeffdfeedf6fbffeffffffffffd6efbffefffffffffcff7ffffffffffffffeffffffffffffff7ffffffffffffffffffff7ffffffffeffff7fffffffff7ffffffbfdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffdffffffffffffffffffffffffffffffff9fffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffbfffbefffffffeffffdfff7ffffbfffefffffffffff7ffffffffffffdffffffffffeffffffffffffffffdffffffbfffffbefefffffffffdffffffffffffffffffffddffffffeffffffeffefffffffffdffffffbfffefffffefbfffff6fffffa7bfffbfffffffdfeffedfedffffffafd3effdfffffeff5daffbeffdfbffb7fffffdffdbfffafffeff7dbf9fcfbffbfdffffffb6ffefb7dff9feffffffffeff7db6f7effefefdffdfffbfff7ff7faedfddffdfdfeffb6dbffeeffffaddbedf4defd3fbf7fafd37bf1ffed7edf69bedbefff9bddbcbf6fbfdb6bfddb7dbe9bdfb7bbedbefa4fb69febe7dfcdb69b7fb6d2e9b7f3697c9 4124 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL20 : Grid := ⟨3, 1413, 0, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1199, 1214, 1259, 1279, 1295, 1343, 1399]), [(2, (.both (.dup 16 (.add 1 (.both (.both (.dup 10 (.both (.dup 2 .one) (.add 52 .one))) (.add 3 (.both (.dup 3 .one) (.add 11 (.both (.dup 24 .one) (.add 96 (.dup 112 .one))))))) (.add 430 .one)))) (.both (.dup 250 (.add 5 (.both (.dup 50 (.add 44 (.dup 100 .one))) (.both (.dup 240 (.add 554 .one)) .one)))) (.both (.dup 32 (.add 2 (.both (.dup 7 .one) (.add 105 (.both (.dup 52 .one) (.add 532 .one)))))) (.both (.dup 160 (.add 119 (.both (.dup 200 .one) (.add 1000 .one)))) (.both (.dup 56 (.add 6 (.dup 833 .one))) (.both (.dup 36 (.add 188 .one)) (.both (.dup 59 .one) (.add 125 (.both (.dup 280 (.add 294 .one)) .one)))))))))), (3, (.both (.dup 9 (.both (.dup 36 (.add 8 (.both (.dup 18 .one) (.add 171 .one)))) (.both (.dup 2 (.dup 4 .one)) (.add 5 (.both (.dup 15 (.dup 75 .one)) (.add 309 .one)))))) (.add 1 (.both (.dup 28 (.add 2 (.both (.dup 70 (.add 38 (.dup 308 .one))) (.both (.dup 24 .one) (.add 668 .one))))) (.both (.dup 540 (.add 18 (.both (.dup 135 (.add 115 (.dup 270 .one))) (.both (.dup 88 .one) (.add 736 .one))))) (.both (.dup 160 (.both (.dup 6 .one) (.add 126 (.dup 352 .one)))) (.add 22 (.both (.dup 25 (.add 1 (.both (.dup 10 .one) (.add 125 .one)))) (.both (.dup 117 (.add 51 (.dup 375 .one))) (.both (.dup 40 .one) (.add 176 (.both (.dup 105 (.add 325 .one)) (.both (.dup 136 .one) (.add 696 (.both (.dup 154 .one) (.add 384 .one)))))))))))))))), (0, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) .one)))) (.add 7 (.both (.dup 12 (.dup 20 .one)) (.add 6 (.both (.dup 2 (.add 40 .one)) (.dup 31 .one)))))) (.add 59 (.both (.dup 20 (.both (.dup 4 .one) (.add 10 (.both (.dup 12 (.add 38 .one)) (.dup 90 .one))))) (.add 3 (.both (.dup 63 (.both (.dup 9 .one) (.add 18 (.dup 24 .one)))) (.add 33 (.both (.dup 3 (.add 93 .one)) (.both (.dup 16 .one) (.add 66 (.dup 48 .one)))))))))) (.add 215 (.both (.both (.dup 80 (.add 24 (.both (.dup 16 .one) (.add 40 (.both (.dup 48 (.add 152 .one)) .one))))) (.both (.dup 27 (.both (.dup 72 .one) (.add 162 (.dup 162 .one)))) (.add 8 (.both (.dup 18 (.add 28 (.dup 234 .one))) (.both (.dup 36 (.add 160 .one)) (.dup 100 .one)))))) (.add 360 (.both (.dup 504 (.both (.dup 18 (.add 54 .one)) (.both (.dup 84 (.add 180 .one)) .one))) (.add 64 (.both (.dup 96 (.add 32 (.both (.dup 160 (.add 192 .one)) .one))) (.both (.dup 16 (.add 640 .one)) (.both (.dup 27 (.add 305 .one)) (.both (.dup 80 .one) (.add 170 (.both (.dup 86 .one) (.add 198 (.dup 207 .one)))))))))))))))], subDigits 0x1affffffff340000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000100044020000000000000000004000100000000000004000000000000000000004000004004000000000000000000000000000000100000000000000000000000001afbefffbe340000000000004000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020001afbffffbf3407ffffffdffffffffffffbfbfffbffffbffffffffffffffffffffffebfffffffffffffffbffffffffbffbffbffffffedefdffffffffffeffefbffffffffe400000040cbfffffffefbefffffffeffffbfefafbbfffed9200000000000000000000000004000000000000000000000000000004000100000000004000000000020001afbefffba340000000100004000000000000100000000000100000000000100000004000004004040000000004000060000000040021020004000000000140000020001bffefffba360ffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffbfffffffffbfffffffffffffbffffffffffffffffffffbfffffdffffeffffffbffffffffffefffffffffffffffffeffffffffffbefffffffffffefffffffffffffbffbffffffffffffffffbfffffffffffffeffffbffffffffffffffffffffffffeffffbfdf7ffffffdfffbfffffbfffefffffffffbffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffe504000040cbf800000124104000005000140105044040122dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffe500100005cc 2992 0x4000000000000000000000000000000000000000000000000100000020000000000000000000000000004000000000000000000000000000000000000000000004000004004000000000000000000000000000000000000000004000000000020001afbefffba3607ffffffdbefffffffeffffbfffafbbfbfedd300000000000100000004000004004040000000004000064000000040000000004000000000040000020001bffffffbe360ffffffffffffffffffffbfbfffbffffffffbffffffffffffffbfffebbfffffbffbfbfffbfffffbffbffbffbffffbfedefdffffffffffeffebbffffdffffefbefffbafff000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000021020000000000000000000000001afbefffbe340000000104104000001000040101044000126e00000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL23 : Grid := ⟨3, 1413, 0, (4, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 447, 449, 479, 485, 511, 524, 539, 559, 566, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 895, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, (.both (.both (.both (.dup 5 (.both (.dup 3 (.both (.dup 1 .one) (.add 26 .one))) (.add 2 (.both (.dup 12 .one) (.add 312 .one))))) (.add 11 (.both (.dup 104 (.add 24 (.both (.dup 84 .one) (.add 244 .one)))) (.both (.dup 6 (.dup 38 .one)) (.add 2 (.both (.dup 16 (.add 418 .one)) (.both (.dup 17 (.add 49 .one)) (.both (.dup 98 (.add 238 .one)) (.dup 114 .one))))))))) (.add 559 (.both (.dup 40 (.dup 240 .one)) (.add 7 (.both (.dup 12 (.add 189 .one)) (.both (.dup 45 (.add 108 .one)) (.dup 329 .one))))))) (.add 1007 (.both (.dup 192 (.dup 144 .one)) (.add 112 (.both (.dup 14 .one) (.add 140 (.both (.dup 16 (.add 20 .one)) (.dup 140 .one))))))))), (1, (.both (.dup 5 (.both (.dup 30 (.add 4 (.both (.dup 10 .one) (.add 65 .one)))) (.both (.dup 2 (.both (.dup 1 .one) (.add 24 .one))) (.add 15 (.both (.dup 40 (.add 119 .one)) (.both (.dup 85 (.add 299 .one)) .one)))))) (.add 11 (.both (.both (.dup 18 (.add 30 (.both (.dup 60 (.add 48 (.dup 102 .one))) (.both (.dup 9 (.add 12 .one)) .one)))) (.both (.dup 16 (.both (.dup 24 (.add 188 .one)) (.both (.dup 32 (.add 52 .one)) .one))) (.add 2 (.both (.dup 4 .one) (.add 42 (.both (.dup 28 .one) (.add 72 (.both (.dup 34 .one) (.add 222 .one))))))))) (.add 420 (.both (.dup 360 (.add 18 (.both (.dup 24 (.add 30 .one)) (.both (.dup 72 (.add 198 .one)) (.dup 450 .one))))) (.both (.dup 105 (.add 93 (.both (.dup 42 .one) (.add 420 .one)))) (.both (.dup 64 (.add 144 (.dup 704 .one))) (.both (.dup 128 (.dup 336 .one)) (.add 168 (.both (.dup 14 (.add 520 .one)) (.both (.dup 75 .one) (.add 600 .one))))))))))))), (3, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 9 .one) (.add 53 (.both (.dup 30 (.add 36 .one)) (.both (.dup 48 (.add 108 .one)) .one)))))) (.add 4 (.both (.dup 32 (.add 35 (.both (.dup 20 (.add 68 .one)) (.both (.dup 40 .one) (.add 152 (.dup 64 .one)))))) (.both (.dup 9 (.add 130 (.both (.dup 45 .one) (.add 108 .one)))) (.both (.dup 11 (.add 40 (.dup 25 .one))) (.both (.dup 30 (.dup 235 .one)) (.add 23 (.both (.dup 4 .one) (.add 77 .one))))))))) (.add 314 (.both (.dup 21 (.dup 69 .one)) (.add 5 (.both (.dup 4 .one) (.add 40 (.both (.dup 18 .one) (.add 60 .one)))))))) (.add 485 (.both (.both (.dup 42 (.add 144 (.dup 138 .one))) (.both (.dup 7 (.add 74 .one)) (.both (.dup 8 (.add 154 .one)) (.both (.dup 26 .one) (.add 234 (.dup 36 .one)))))) (.add 354 (.both (.dup 288 (.add 24 (.both (.dup 36 (.add 108 .one)) .one))) (.both (.dup 56 (.dup 184 .one)) (.add 105 (.dup 189 .one)))))))))], subDigits 0x3ffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000004004000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000004 4480 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffbffbfffffffffffffffffc0000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL29 : Grid := ⟨12, 1264, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 566, 599, 629, 639, 647, 671, 699, 944, 959, 1079]), [(0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (1, (.both (.both (.dup 11 (.both (.dup 22 (.dup 44 .one)) (.add 88 (.dup 55 .one)))) (.add 121 .one)) (.add 286 .one))), (12, (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 121 (.both (.dup 154 (.add 22 (.both (.dup 33 (.add 44 .one)) .one))) (.both (.dup 88 .one) (.add 308 .one))))) (.add 484 (.both (.dup 396 (.add 33 (.both (.dup 44 (.add 132 .one)) (.both (.dup 66 .one) (.add 264 .one))))) (.both (.dup 275 (.both (.dup 55 .one) (.add 385 .one))) (.add 121 (.dup 77 .one))))))), (9, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.both (.dup 7 (.add 11 .one)) .one)))) (.add 11 (.both (.dup 2 (.dup 4 .one)) (.add 20 .one)))) (.add 34 (.both (.dup 8 (.add 5 (.both (.dup 16 .one) (.add 32 (.dup 88 .one))))) (.both (.dup 16 (.add 19 (.dup 58 .one))) (.both (.dup 1 .one) (.add 25 (.both (.dup 3 .one) (.add 21 (.both (.dup 22 (.add 59 .one)) (.dup 129 .one)))))))))) (.add 255 (.both (.both (.dup 24 .one) (.add 68 .one)) (.add 149 .one))))), (4, (.both (.both (.dup 1 .one) (.add 3 (.both (.dup 1 .one) (.add 2 .one)))) (.add 10 (.dup 1 .one))))], subDigits 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 5928 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH17 : Grid := ⟨6, 1853, 0, (7, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 297, 341, 374, 429, 451, 649, 682, 693, 759, 869, 913, 1045, 1309, 1375, 1397, 1529, 1573, 1749]), [(1, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (6, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 132 (.both (.dup 198 .one) (.add 594 .one))) (.add 825 .one))))), (0, (.both (.both (.both (.dup 5 (.dup 30 .one)) (.add 15 (.both (.dup 10 (.add 50 .one)) .one))) (.add 275 .one)) (.add 555 (.both (.dup 80 .one) (.add 560 (.dup 160 .one)))))), (4, (.both (.dup 21 (.both (.dup 14 .one) (.add 56 .one))) (.add 7 (.both (.dup 112 (.both (.dup 42 .one) (.add 98 .one))) (.add 238 .one))))), (5, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 .one) (.add 215 .one)))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.dup 32 .one) (.add 56 (.dup 40 .one))))))], subDigits 0x1000a009822106173acf0992833344a3d24d29d9f38c27fbaf9bdfed3ddab3cded9ba6cbecabdffbf7beff9ffdfdf7efffffeffffdb7ffbfffebffdffffffefffffefffefaffffffffffffffffffffffffffeefffffffffffffffffffffffffffffffffffeffffffffffffc 11928 0x1200000000000000000040000004058004000044002c0800804814800624000a42300340410a4951041f4208098a041b2a4d2100000080c0200240000518880010000200000310008000e0d5410016587a4682279d01e1917e8af3795e7d1d7c9f7f4f5ff7bfeffdf9ff7efeffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH16 : Grid := ⟨5, 1853, 2, (0, [0, 5, 15, 30, 35, 65, 75, 135, 155, 315, 555, 635, 1115, 1275]), [(0, (.both (.dup 256 (.dup 128 .one)) (.add 896 (.dup 384 .one)))), (4, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 726 .one))))), (5, (.both (.both (.both (.dup 33 (.both (.dup 66 (.both (.dup 22 .one) (.add 154 .one))) (.add 11 (.dup 330 .one)))) (.add 77 (.both (.dup 88 (.dup 132 .one)) (.add 66 (.dup 308 .one))))) (.add 605 (.both (.dup 176 (.dup 264 .one)) (.add 77 (.both (.dup 77 .one) (.add 231 .one)))))) (.add 1221 (.both (.dup 352 (.dup 176 .one)) (.add 88 (.both (.dup 66 .one) (.add 220 .one))))))), (2, (.both (.dup 21 (.both (.dup 14 .one) (.add 56 .one))) (.add 7 (.both (.dup 112 (.both (.dup 42 .one) (.add 98 .one))) (.add 238 .one))))), (3, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 .one) (.add 215 .one)))))), (1, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.both (.dup 24 (.add 32 .one)) .one) (.add 224 .one)))))], subDigits 0x1000a009822106173acf0992833344a3d24d29d9f38c27fbaf9bdfed3ddab3cded9ba6cbecabdffbf7beff9ffdfdf7efffffeffffdb7ffbfffebffdffffffefffffefffefaffffffffffffffffffffffffffef 12124 0x80000000000000000000000000000000000000000000000000000000000000000000000800001000040000000000000000000000000000008000200000040004058a0000204000a80800004800004000080202000100000000c000024000050880001000000000001000800060d5418016583a4682259d01e1917c8af1795e3d1d7c9f7f4f5ff7bfeffdf9ff7efeffbffffefeffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL24 : Grid := ⟨4, 1135, 3, (0, [0, 1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 111, 119, 125, 127, 143, 149, 159, 161, 167, 174, 191, 209, 215, 224, 239, 242, 269, 279, 287, 299, 314, 323, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133]), [(4, (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 27 (.both (.dup 8 (.add 12 .one)) (.both (.dup 42 .one) (.add 132 .one)))))) (.add 8 (.both (.dup 360 (.add 9 (.both (.dup 6 .one) (.add 27 (.both (.dup 81 .one) (.add 270 .one)))))) (.both (.dup 48 (.add 6 (.both (.dup 49 .one) (.add 385 (.dup 112 .one))))) (.both (.dup 143 (.add 16 (.both (.dup 7 .one) (.add 75 .one)))) (.both (.dup 27 (.dup 45 .one)) (.add 12 (.both (.dup 21 (.add 483 .one)) (.both (.dup 129 .one) (.add 399 (.dup 220 .one))))))))))) (.add 809 (.both (.both (.dup 30 (.dup 240 .one)) (.add 54 (.both (.dup 36 (.dup 108 .one)) (.add 32 (.both (.dup 15 (.add 49 .one)) .one))))) (.add 324 .one))))), (1, (.both (.both (.both (.dup 24 (.both (.dup 3 (.both (.dup 2 .one) (.add 20 .one))) (.add 7 (.both (.dup 44 (.add 4 (.both (.dup 4 .one) (.add 244 .one)))) (.both (.dup 9 (.add 64 .one)) (.both (.dup 56 (.add 136 .one)) .one)))))) (.add 1 (.both (.dup 5 (.both (.dup 3 .one) (.add 7 (.both (.dup 61 .one) (.add 126 (.dup 180 .one)))))) (.add 13 (.both (.dup 10 (.add 39 (.both (.dup 36 .one) (.add 96 (.dup 200 .one))))) (.both (.dup 48 (.both (.dup 78 (.add 147 .one)) .one)) (.add 3 (.both (.dup 14 (.add 157 .one)) (.both (.dup 15 (.add 17 .one)) (.both (.dup 16 (.add 94 .one)) (.dup 207 .one))))))))))) (.add 404 (.both (.dup 2 (.add 43 .one)) (.both (.dup 12 (.add 15 .one)) .one)))) (.add 524 (.both (.dup 360 (.add 15 (.both (.dup 72 (.add 108 .one)) .one))) (.both (.dup 35 (.dup 115 .one)) (.add 42 (.both (.dup 9 .one) (.add 33 (.both (.dup 30 .one) (.add 100 (.both (.dup 105 (.add 245 .one)) .one))))))))))), (0, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 .one)) (.dup 20 .one)))) (.add 34 (.both (.dup 36 (.add 1 (.both (.dup 3 (.add 9 .one)) (.both (.dup 4 (.add 24 .one)) (.dup 18 .one))))) (.both (.dup 30 (.add 5 (.both (.dup 10 .one) (.add 35 .one)))) (.both (.dup 7 (.add 21 .one)) (.dup 77 .one)))))) (.add 125 (.both (.both (.dup 14 (.both (.dup 35 (.add 49 .one)) (.dup 130 .one))) (.add 2 (.both (.dup 6 (.add 16 (.dup 18 .one))) (.both (.dup 15 (.add 97 (.dup 75 .one))) (.both (.dup 4 (.add 192 .one)) (.both (.dup 32 .one) (.add 64 (.dup 88 .one)))))))) (.add 210 (.both (.dup 240 (.both (.dup 32 (.add 64 .one)) (.both (.dup 40 (.add 224 .one)) .one))) (.add 14 (.both (.dup 70 (.both (.dup 28 .one) (.add 280 .one))) (.add 55 (.both (.dup 135 (.dup 270 .one)) (.add 45 (.both (.dup 75 .one) (.add 510 .one)))))))))))))], subDigits 0xe8000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbf10000000000000000000000000000100000000000000000100000000020000000000000000100000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffefffffffffffffffffefffffffffdffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbff8000000000000000000000000000100000000000000000000000000000000000000100000100000000000000000000800000000000000000000000000000000000000008 4692 0xe8000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000004007fffffffffffffffffffffffffffefffffffffffffffffefffffffffdffffffffffefffffeffffffffffffffffffff7fffffffffffffffffeffffffffbeffffefbefbf10000000000000000000000000000100000000000000000100000000020000000000000000100000000000000000000000000000000000000000000000000000000004007ffffffffffffffffffffffdffffefffffffffeffffaffffb6da0000200000000036f3fffefffffffe000000004dc0000000000000000000000000000000000000004007fffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffffeffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffbff80000000000000000000000000001000000000000000001000000000200000000000000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004100001041000e8000000000000000000000000000000000000010000500104925ffffffffffffffc90c000000000001ffffffffb240⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL27 : Grid := ⟨13, 1025, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 24, 27, 31, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 159, 161, 167, 174, 188, 191, 215, 224, 239, 242, 255, 279, 287, 299, 314, 319, 335, 349, 359, 377, 404, 419, 485, 524, 539, 566, 575, 629]), [(0, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (10, (.both (.both (.dup 19 (.both (.dup 1 .one) (.add 44 .one))) (.add 2 (.both (.dup 1 (.dup 4 .one)) (.add 9 (.dup 16 .one))))) (.add 314 .one))), (13, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (9, (.both (.both (.both (.dup 20 (.both (.dup 100 (.add 7 (.both (.dup 12 .one) (.add 52 .one)))) (.both (.dup 6 (.dup 63 .one)) (.add 9 (.dup 5 .one))))) (.add 1 (.both (.dup 72 (.add 7 (.both (.dup 9 (.add 45 .one)) (.both (.dup 24 (.add 63 .one)) .one)))) (.both (.dup 1 (.dup 2 .one)) (.add 14 (.both (.dup 3 (.add 173 .one)) (.both (.dup 7 (.add 89 .one)) (.both (.dup 11 (.add 29 .one)) (.dup 146 .one))))))))) (.add 209 (.both (.dup 6 .one) (.add 14 .one)))) (.add 319 (.both (.both (.dup 12 (.add 4 (.dup 96 .one))) (.both (.dup 6 (.add 58 .one)) .one)) (.add 256 .one))))), (4, (.both (.both (.both (.dup 2 (.both (.dup 4 (.dup 7 .one)) (.add 15 (.dup 14 .one)))) (.add 1 (.both (.dup 9 (.add 13 (.dup 12 .one))) (.dup 18 .one)))) (.add 39 (.both (.dup 24 (.both (.dup 8 .one) (.add 20 (.both (.dup 15 (.add 21 .one)) .one)))) (.add 2 (.both (.dup 2 (.add 12 .one)) (.both (.dup 3 .one) (.add 48 (.both (.dup 4 (.add 18 .one)) (.dup 38 .one))))))))) (.add 188 (.dup 27 .one))))], subDigits 0x1 12420 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL33 : Grid := ⟨10, 1012, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 74, 79, 80, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 279, 314, 319, 335, 349, 377, 399, 404, 419, 503, 511, 524, 566, 599, 647, 671, 674, 699, 755, 809]), [(0, (.dup 715 (.both (.dup 143 .one) (.add 286 .one)))), (10, (.both (.both (.dup 8 (.dup 1 .one)) (.add 11 .one)) (.add 671 .one))), (9, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 6 .one))) (.add 4 .one)) (.add 35 (.both (.dup 18 (.both (.dup 9 (.add 27 .one)) (.both (.dup 30 (.add 126 .one)) (.dup 216 .one)))) (.add 20 (.both (.dup 64 (.add 8 (.both (.dup 32 (.dup 160 .one)) (.add 152 .one)))) (.both (.dup 84 (.dup 184 .one)) (.add 14 (.both (.dup 7 (.add 35 .one)) (.both (.dup 65 .one) (.add 173 (.dup 72 .one))))))))))) (.add 404 (.both (.both (.dup 7 (.add 155 .one)) (.both (.dup 8 (.add 99 .one)) (.both (.dup 15 .one) (.add 43 (.dup 38 .one))))) (.add 225 (.both (.dup 24 (.add 18 (.dup 192 .one))) (.both (.dup 10 .one) (.add 90 (.both (.dup 12 (.add 240 .one)) (.both (.dup 36 .one) (.add 90 (.both (.dup 49 (.add 86 .one)) .one)))))))))))), (7, (.both (.both (.dup 8 (.add 3 (.dup 4 (.dup 24 .one)))) (.both (.dup 32 (.add 2 (.dup 77 .one))) (.both (.dup 1 .one) (.add 44 (.both (.dup 5 .one) (.add 11 (.dup 40 .one))))))) (.add 199 (.dup 52 .one)))), (4, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.dup 5 .one)))) (.add 11 (.both (.dup 3 (.add 6 .one)) .one))) (.add 26 (.both (.dup 7 (.add 1 (.both (.dup 28 .one) (.add 77 .one)))) (.both (.dup 10 (.add 27 (.dup 16 .one))) (.both (.dup 18 (.dup 45 .one)) (.add 5 .one)))))) (.add 143 (.both (.dup 18 .one) (.add 45 (.dup 3 .one))))))], subDigits 0x1 9720 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ffffffffffffffffffa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa000000000000000000600000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL26 : Grid := ⟨12, 1001, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 215, 224, 239, 242, 279, 299, 314, 319, 323, 335, 349, 359, 377, 404, 431, 447, 449, 479, 485, 524, 539, 566, 599, 674, 699, 719, 755, 767, 809, 895]), [(0, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (12, (.both (.both (.dup 77 (.add 11 (.both (.dup 11 .one) (.add 209 (.dup 154 .one))))) (.dup 55 (.both (.dup 143 (.add 286 .one)) .one))) (.add 517 (.both (.dup 66 (.both (.dup 22 .one) (.add 176 (.both (.dup 99 (.add 121 .one)) .one)))) (.add 132 (.both (.dup 33 .one) (.add 132 (.dup 88 .one)))))))), (9, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 10 (.add 30 .one)) .one)))) (.add 7 (.both (.dup 56 (.both (.dup 2 (.add 6 .one)) .one)) (.add 12 (.both (.dup 7 .one) (.add 43 .one)))))) (.add 134 (.dup 5 .one))) (.add 223 (.both (.both (.dup 5 (.add 91 .one)) (.both (.dup 13 (.add 19 .one)) .one)) (.add 100 (.both (.dup 12 .one) (.add 60 (.both (.dup 38 (.add 64 .one)) .one)))))))), (10, (.both (.both (.dup 1 .one) (.add 13 (.dup 4 (.both (.dup 2 .one) (.add 7 .one))))) (.add 62 (.both .one (.add 17 (.both (.dup 1 .one) (.add 4 .one))))))), (4, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 13 .one))) (.add 8 .one)) (.add 26 (.dup 5 .one))) (.add 80 .one)))], subDigits 0x6c 11960 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL25 : Grid := ⟨13, 1253, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 188, 191, 199, 209, 215, 239, 242, 255, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 431, 447, 511, 647]), [(0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (13, (.both (.dup 572 (.both (.dup 143 .one) (.add 429 .one))) (.add 858 .one))), (12, (.dup 231 (.both (.dup 77 .one) (.add 154 .one)))), (4, (.both (.both (.dup 10 (.add 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 52 .one))) (.add 3 (.both (.dup 3 (.add 27 .one)) .one))))) (.both (.dup 8 (.both (.dup 12 (.add 15 .one)) (.dup 47 .one))) (.add 2 (.both (.dup 3 (.add 24 .one)) (.dup 60 .one))))) (.add 95 (.both (.both (.dup 2 (.add 30 (.dup 34 .one))) (.both (.dup 7 (.add 9 .one)) (.dup 44 .one))) (.add 128 .one))))), (9, (.both (.dup 20 (.both (.both (.dup 8 (.add 3 (.both (.dup 1 (.add 3 .one)) .one))) (.dup 19 .one)) (.add 59 (.both (.dup 4 .one) (.add 10 .one))))) (.add 1 (.both (.both (.dup 42 (.add 1 (.both (.dup 9 (.add 51 .one)) (.both (.dup 11 .one) (.add 27 .one))))) (.both (.dup 33 (.add 7 (.dup 39 .one))) (.dup 3 .one))) (.add 166 .one))))), (10, (.both (.both (.dup 5 .one) (.add 8 (.dup 3 .one))) (.add 19 (.dup 5 .one))))], subDigits 0x1 15660 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


-- Each decision is checked separately by the kernel.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem checkedGrids :
    (((((gridL21.ok = true ∧ gridL22.ok = true) ∧ (gridL28.ok = true ∧ (gridH19.ok = true ∧ gridH20.ok = true))) ∧ ((gridL32.ok = true ∧ gridL36.ok = true) ∧ (gridH31.ok = true ∧ (gridH27.ok = true ∧ gridH15.ok = true)))) ∧ (((gridH34.ok = true ∧ gridH36.ok = true) ∧ (gridL19.ok = true ∧ (gridH23.ok = true ∧ gridL34.ok = true))) ∧ ((gridL17.ok = true ∧ gridH28.ok = true) ∧ (gridH24.ok = true ∧ (gridH32.ok = true ∧ gridL30.ok = true))))) ∧ ((((gridH26.ok = true ∧ gridL16.ok = true) ∧ (gridH25.ok = true ∧ (gridH33.ok = true ∧ gridH29.ok = true))) ∧ ((gridH30.ok = true ∧ gridL15.ok = true) ∧ (gridH21.ok = true ∧ (gridL31.ok = true ∧ gridH22.ok = true)))) ∧ (((gridL20.ok = true ∧ gridL23.ok = true) ∧ (gridL29.ok = true ∧ (gridH17.ok = true ∧ gridH16.ok = true))) ∧ ((gridL24.ok = true ∧ gridL27.ok = true) ∧ (gridL33.ok = true ∧ (gridL26.ok = true ∧ gridL25.ok = true)))))) := by
  have hL21 : gridL21.ok = true := by decide +kernel
  have hL22 : gridL22.ok = true := by decide +kernel
  have hL28 : gridL28.ok = true := by decide +kernel
  have hH19 : gridH19.ok = true := by decide +kernel
  have hH20 : gridH20.ok = true := by decide +kernel
  have hL32 : gridL32.ok = true := by decide +kernel
  have hL36 : gridL36.ok = true := by decide +kernel
  have hH31 : gridH31.ok = true := by decide +kernel
  have hH27 : gridH27.ok = true := by decide +kernel
  have hH15 : gridH15.ok = true := by decide +kernel
  have hH34 : gridH34.ok = true := by decide +kernel
  have hH36 : gridH36.ok = true := by decide +kernel
  have hL19 : gridL19.ok = true := by decide +kernel
  have hH23 : gridH23.ok = true := by decide +kernel
  have hL34 : gridL34.ok = true := by decide +kernel
  have hL17 : gridL17.ok = true := by decide +kernel
  have hH28 : gridH28.ok = true := by decide +kernel
  have hH24 : gridH24.ok = true := by decide +kernel
  have hH32 : gridH32.ok = true := by decide +kernel
  have hL30 : gridL30.ok = true := by decide +kernel
  have hH26 : gridH26.ok = true := by decide +kernel
  have hL16 : gridL16.ok = true := by decide +kernel
  have hH25 : gridH25.ok = true := by decide +kernel
  have hH33 : gridH33.ok = true := by decide +kernel
  have hH29 : gridH29.ok = true := by decide +kernel
  have hH30 : gridH30.ok = true := by decide +kernel
  have hL15 : gridL15.ok = true := by decide +kernel
  have hH21 : gridH21.ok = true := by decide +kernel
  have hL31 : gridL31.ok = true := by decide +kernel
  have hH22 : gridH22.ok = true := by decide +kernel
  have hL20 : gridL20.ok = true := by decide +kernel
  have hL23 : gridL23.ok = true := by decide +kernel
  have hL29 : gridL29.ok = true := by decide +kernel
  have hH17 : gridH17.ok = true := by decide +kernel
  have hH16 : gridH16.ok = true := by decide +kernel
  have hL24 : gridL24.ok = true := by decide +kernel
  have hL27 : gridL27.ok = true := by decide +kernel
  have hL33 : gridL33.ok = true := by decide +kernel
  have hL26 : gridL26.ok = true := by decide +kernel
  have hL25 : gridL25.ok = true := by decide +kernel
  exact ⟨⟨⟨⟨⟨hL21, hL22⟩, ⟨hL28, ⟨hH19, hH20⟩⟩⟩, ⟨⟨hL32, hL36⟩, ⟨hH31, ⟨hH27, hH15⟩⟩⟩⟩, ⟨⟨⟨hH34, hH36⟩, ⟨hL19, ⟨hH23, hL34⟩⟩⟩, ⟨⟨hL17, hH28⟩, ⟨hH24, ⟨hH32, hL30⟩⟩⟩⟩⟩, ⟨⟨⟨⟨hH26, hL16⟩, ⟨hH25, ⟨hH33, hH29⟩⟩⟩, ⟨⟨hH30, hL15⟩, ⟨hH21, ⟨hL31, hH22⟩⟩⟩⟩, ⟨⟨⟨hL20, hL23⟩, ⟨hL29, ⟨hH17, hH16⟩⟩⟩, ⟨⟨hL24, hL27⟩, ⟨hL33, ⟨hL26, hL25⟩⟩⟩⟩⟩⟩

theorem doneL21 : gridL21.ok = true := checkedGrids.1.1.1.1.1
theorem doneL22 : gridL22.ok = true := checkedGrids.1.1.1.1.2
theorem doneL28 : gridL28.ok = true := checkedGrids.1.1.1.2.1
theorem doneH19 : gridH19.ok = true := checkedGrids.1.1.1.2.2.1
theorem doneH20 : gridH20.ok = true := checkedGrids.1.1.1.2.2.2
theorem doneL32 : gridL32.ok = true := checkedGrids.1.1.2.1.1
theorem doneL36 : gridL36.ok = true := checkedGrids.1.1.2.1.2
theorem doneH31 : gridH31.ok = true := checkedGrids.1.1.2.2.1
theorem doneH27 : gridH27.ok = true := checkedGrids.1.1.2.2.2.1
theorem doneH15 : gridH15.ok = true := checkedGrids.1.1.2.2.2.2
theorem doneH34 : gridH34.ok = true := checkedGrids.1.2.1.1.1
theorem doneH36 : gridH36.ok = true := checkedGrids.1.2.1.1.2
theorem doneL19 : gridL19.ok = true := checkedGrids.1.2.1.2.1
theorem doneH23 : gridH23.ok = true := checkedGrids.1.2.1.2.2.1
theorem doneL34 : gridL34.ok = true := checkedGrids.1.2.1.2.2.2
theorem doneL17 : gridL17.ok = true := checkedGrids.1.2.2.1.1
theorem doneH28 : gridH28.ok = true := checkedGrids.1.2.2.1.2
theorem doneH24 : gridH24.ok = true := checkedGrids.1.2.2.2.1
theorem doneH32 : gridH32.ok = true := checkedGrids.1.2.2.2.2.1
theorem doneL30 : gridL30.ok = true := checkedGrids.1.2.2.2.2.2
theorem doneH26 : gridH26.ok = true := checkedGrids.2.1.1.1.1
theorem doneL16 : gridL16.ok = true := checkedGrids.2.1.1.1.2
theorem doneH25 : gridH25.ok = true := checkedGrids.2.1.1.2.1
theorem doneH33 : gridH33.ok = true := checkedGrids.2.1.1.2.2.1
theorem doneH29 : gridH29.ok = true := checkedGrids.2.1.1.2.2.2
theorem doneH30 : gridH30.ok = true := checkedGrids.2.1.2.1.1
theorem doneL15 : gridL15.ok = true := checkedGrids.2.1.2.1.2
theorem doneH21 : gridH21.ok = true := checkedGrids.2.1.2.2.1
theorem doneL31 : gridL31.ok = true := checkedGrids.2.1.2.2.2.1
theorem doneH22 : gridH22.ok = true := checkedGrids.2.1.2.2.2.2
theorem doneL20 : gridL20.ok = true := checkedGrids.2.2.1.1.1
theorem doneL23 : gridL23.ok = true := checkedGrids.2.2.1.1.2
theorem doneL29 : gridL29.ok = true := checkedGrids.2.2.1.2.1
theorem doneH17 : gridH17.ok = true := checkedGrids.2.2.1.2.2.1
theorem doneH16 : gridH16.ok = true := checkedGrids.2.2.1.2.2.2
theorem doneL24 : gridL24.ok = true := checkedGrids.2.2.2.1.1
theorem doneL27 : gridL27.ok = true := checkedGrids.2.2.2.1.2
theorem doneL33 : gridL33.ok = true := checkedGrids.2.2.2.2.1
theorem doneL26 : gridL26.ok = true := checkedGrids.2.2.2.2.2.1
theorem doneL25 : gridL25.ok = true := checkedGrids.2.2.2.2.2.2

end SunCheck14
end

-- LocalK14R015
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need15 : Fin 14 → ℕ := ![143, 11, 6237, 25, 1, 27, 256, 1, 675, 7, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base15 : Fin 14 → ℕ := ![143, 11, 6237, 2700, 1, 540, 34560, 1, 2700, 3780, 1, 17820, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels15 : Panels := ⟨1, 540, 3001860, [], subDigits 0x2 21888 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100004004000000004000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5570, 5571, 5574, 5575]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5573, 5574, 5576, 5577]), (0x924924924924924024104024120100800900000000904020004000104024024000100120800000000000000000000000000000000000000000000000000000000000000, [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5574, 5575, 5576]), (0x40000040000000000000000000000000000000000000000000000001008040000000000000000000000000000000000000000, [5559, 5560, 5562, 5563, 5565, 5566, 5567, 5570, 5571, 5574, 5575, 5578, 5579, 5583]), (0x492492492492492d92ca2800800820024024920924020904920924820900800924824804100000000000000000000000000000000000000000000000000000000000000, [5559, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5575, 5578]), (0x100000000000000000000000000000000000000000000000000000000000, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5571, 5572, 5573, 5574, 5576, 5577]), (0x24020004004104124100100100000100004004000004004000004000000080, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5571, 5572, 5574, 5575, 5576]), (0x80000000000000000000000000000000000000000000100000000000000000000, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5572, 5573, 5575, 5576, 5577]), (0x10492492492492492492492412490412492492492492492492412492c96db2db0cb2c92cb6cb6cb6db6cb6d30db2db6cb2db2d36db0db6cb6d36, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5577, 5578]), (0x249249249249249249249249249249249209249209249249249249249249249249249249249249249249249248241209249249249249249249249249249249249209249, [5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5573, 5574, 5578, 5582]), (0x2080000000000000000000000000000000000000000000000000000000082000000000000080000000100000, [5560, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5571, 5572, 5574, 5575, 5576, 5579]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5560, 5562, 5563, 5564, 5565, 5566, 5567, 5569, 5570, 5571, 5574, 5575, 5577, 5578]), (0x2000000000000000000000000000000000000000002000000000, [5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570, 5573, 5574, 5575, 5578]), (0x40000, [5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570, 5571, 5573, 5574, 5575, 5578, 5584])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs15 :
    Inputs 5443200000 840 82 1080000 600061 0 3 need15 base15 gridL15 gridH15 panels15 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows15 : panels15.ok gridL15.out gridH15.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected15 : Needed14_15 :=
  bands doneL15 doneH15 inputs15 rows15
    (xs := needed14_15) (by decide +kernel)

end SunCheck14
end

-- LocalK14R016
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need16 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 675, 1, 256, 27, 7, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base16 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 2700, 1, 34560, 540, 3780, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels16 : Panels := ⟨1, 540, 5004471, [], subDigits 0x1 22076 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [9271, 9272, 9273, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9288, 9289, 9290, 9291])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs16 :
    Inputs 5443200000 840 145 1080000 602417 1 5 need16 base16 gridL16 gridH16 panels16 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows16 : panels16.ok gridL16.out gridH16.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected16 : Needed14_16 :=
  bands doneL16 doneH16 inputs16 rows16
    (xs := needed14_16) (by decide +kernel)

end SunCheck14
end

-- LocalK14R017
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need17 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 675, 256, 1, 27, 7, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base17 : Fin 14 → ℕ := ![3575, 22, 6237, 1, 1, 2700, 34560, 1, 540, 3780, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels17 : Panels := ⟨1, 540, 5004471, [], subDigits 0x4 22068 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9268, 9269, 9271, 9272, 9273, 9274, 9275, 9276, 9277, 9278, 9280, 9281, 9282, 9283, 9284, 9285, 9292]), (0x800000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9270, 9272, 9273, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9287]), (0xffffdfdff5ffdf7ff7fd7ffffffff7fdfff7ffefdf7fffff757dfffffdffdd7dffddffffffffff7fffffffefff5ff7fffdffffdffddffffdfffdfffffffdfffdefffff7, [9269, 9273, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285]), (0x800000000000000000000000000000000000000000000000000000000, [9269, 9273, 9274, 9275, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9289]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9273, 9274, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9288]), (0x20000000000000000000000000000000000020000000800000000000020000020000000000000000000000000000000000000020000000020000000000000000000, [9269, 9274, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [9269, 9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287]), (0x2002080000080000000080200080010000000000a8200000000208200200000000000000000001000200800020000200200000200000000000200021000008, [9275, 9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9289]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9275, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9289]), (0x800000000000000000000000000000000000000000000, [9276, 9277, 9278, 9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9288, 9289])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs17 :
    Inputs 5443200000 840 250 1080000 567858 1 5 need17 base17 gridL17 gridH17 panels17 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows17 : panels17.ok gridL17.out gridH17.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected17 : Needed14_17 :=
  bands doneL17 doneH17 inputs17 rows17
    (xs := needed14_17) (by decide +kernel)

end SunCheck14
end

-- LocalK14R019
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need19 : Fin 14 → ℕ := ![143, 77, 891, 1, 5120, 27, 1, 1, 189, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base19 : Fin 14 → ℕ := ![143, 41580, 17820, 1, 5120, 540, 1, 1, 3780, 540, 1, 17820, 11264, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels19 : Panels := ⟨1, 540, 902880, [], subDigits 0x2 20744 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x137640, [1672, 1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1686, 1688, 1689, 1690, 1691, 1693, 1695]), (0xfffffffffffffffffffffe26e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1672, 1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691]), (0x1d910000000027fffff4904000000000000000000600201e7fffed249000000028800800000000000000000000000000000800000000000000, [1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691]), (0x40000000000000000004000000800000000008000000000800000000000004000000000000040004000000000000000000000000000, [1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1688, 1689, 1690, 1691, 1695]), (0xfffbffffd800000b6fbfffbffffff7fffffff9ff5fe18000125b6fffffffd77fb7ffffffffffffbfffbffffffffffff7ffffffffec89bf, [1673, 1674, 1675, 1676, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1686, 1688, 1689, 1690, 1691, 1693, 1695])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs19 :
    Inputs 5443200000 840 76 1080000 1470574 0 1 need19 base19 gridL19 gridH19 panels19 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows19 : panels19.ok gridL19.out gridH19.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected19 : Needed14_19 :=
  bands doneL19 doneH19 inputs19 rows19
    (xs := needed14_19) (by decide +kernel)

end SunCheck14
end

-- LocalK14R020
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need20 : Fin 14 → ℕ := ![143, 11264, 891, 25, 1, 189, 1, 1, 675, 1024, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base20 : Fin 14 → ℕ := ![77220, 11264, 17820, 2700, 1, 3780, 1, 1, 2700, 1024, 1, 17820, 41580, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels20 : Panels := ⟨1, 540, 5652, [], subDigits 0x8 17024 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 18, 19, 21]), (0x800000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 13, 14, 15, 16, 18, 19, 21]), (0x4000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 15, 16, 18, 19, 21, 22, 24]), (0x7fffffedbefbfffffaffbebfefafbbfbfed9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 15, 17, 18, 19, 21, 22]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 13, 14, 15, 16, 18, 19, 21]), (0x40000000000000000000000000000000140000000000000004000000004000004000000100000000000000100004000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 18, 19, 22]), (0x1000, [11, 12, 13, 14, 15, 16, 18, 19, 23, 26]), (0x40000, [11, 12, 13, 14, 15, 17, 18, 22, 25, 26]), (0x100000000000000000000000, [11, 12, 13, 14, 16, 17, 18, 19, 20]), (0x4000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 19, 25]), (0x100000000000, [11, 12, 14, 15, 16, 17, 18, 20]), (0x40000000004000000000000040000000000000000000040000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 20, 22]), (0x100000000, [11, 12, 14, 15, 16, 19, 23, 25, 26]), (0x4000000000, [11, 12, 14, 15, 17, 18, 19, 20, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 22, 24, 25]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 15, 16, 17, 18, 20, 22, 24]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 15, 16, 17, 19, 20, 22, 24]), (0x20000000000000000, [11, 12, 16, 17, 18, 20, 21, 22, 23]), (0x4100000001000000001044000122cfffffffffffefbfffebbfffffbffbfbfffbfffffbffbf9bffbffffbbedeedfffbfffffbeffebbffffdfffe400000000c9f, [11, 13, 14, 15, 16, 17, 18, 19, 22]), (0x4000000000000000000000000000000000000000000, [11, 13, 14, 15, 16, 18, 19, 21, 22]), (0x100000000000000000000000000000000000000, [11, 13, 14, 15, 17, 19, 21, 22, 24]), (0x4000000000000000000000000000, [11, 13, 15, 16, 17, 18, 19, 21, 22]), (0x20000000000000000000000000000000000000000000000000000, [11, 14, 15, 16, 17, 18, 19, 20, 22]), (0x100000000000000000100000000000100000000000100000000000000000000000000000000040000000000000000004000000000000000000000000000000000, [11, 14, 15, 16, 17, 19, 20, 22]), (0x20, [11, 15, 16, 17, 19, 20, 22, 25]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 15, 16, 18, 19, 20, 21, 22, 23]), (0x21020000000000000000000000000000000000000, [12, 13, 14, 15, 16, 17, 18, 19, 20]), (0x4000, [12, 14, 15, 16, 19, 23, 24, 25, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [12, 16, 17, 19, 20, 21, 22, 23, 24]), (0x1afbefffba340, [15, 18, 19, 20, 21, 23, 24, 26])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs20 :
    Inputs 5443200000 840 247 1080000 846202 4 0 need20 base20 gridL20 gridH20 panels20 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows20 : panels20.ok gridL20.out gridH20.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected20 : Needed14_20 :=
  bands doneL20 doneH20 inputs20 rows20
    (xs := needed14_20) (by decide +kernel)

end SunCheck14
end

-- LocalK14R021
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need21 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base21 : Fin 14 → ℕ := ![1001, 7040, 891, 1, 5120, 17280, 1, 4480, 17280, 640, 1, 891, 56320, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels21 : Panels := ⟨1, 640, 967680, [], subDigits 0x2 14084 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000000000000000000100000000080000000008000001000040000040000200000000400000000000000000000080000000000000280080208000000000000000000000000000000000000000, [1513, 1514, 1517, 1530]), (0x800000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1518, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1523, 1530]), (0x8000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1530, 1531]), (0x800000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1525, 1530, 1532]), (0x8000000000000000000800000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1529, 1530]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1529, 1534]), (0x280000000000000000000000201008000000000004000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1530, 1535]), (0x802000000002200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000, [1513, 1516, 1530, 1535]), (0x4000010400000000000000000000400000000000000080000000000000000000000080000000000200000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1518, 1530]), (0x1000000000000000000000180000000000000000000000, [1513, 1517, 1519, 1530]), (0x2000000000000000000000000000000000000, [1513, 1517, 1520, 1530]), (0x1000001000000000000000000000000000000000000000000000000000000000000000000000008000008000002000000000000000000000080000000000000000000000000, [1513, 1517, 1525, 1530]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1527, 1530]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000000000000000000000000000000000000000000000, [1513, 1517, 1530, 1535]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1518, 1520, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1518, 1526, 1531]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1519, 1520, 1530]), (0x1000000000000000000000000000000008019000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1519, 1526, 1530]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1520, 1524, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1520, 1527, 1531]), (0x80000080000000000080800080008000000000000080010080000008000000000000080000000080080000000000000000000000000000000000000, [1513, 1523, 1525, 1530]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1523, 1531, 1536]), (0x8000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1524, 1530, 1535]), (0x800000000000000000000000000000, [1513, 1524, 1531, 1532]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1525, 1526, 1530]), (0x80000040000000800000000000000000200000200000000080000040000000000000000000000000800000000000001000000022000000000002000000808000000000000000000000, [1513, 1528, 1530, 1535]), (0x10000000000000000000000004004000004000000010000000000000000000000000000000000000000000000000004000000000100000000000000000000000000, [1514, 1515, 1518, 1531]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1525, 1530]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1524, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1525, 1526, 1533]), (0x8000000000, [1514, 1515, 1528, 1530]), (0x10000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1531, 1532]), (0x1000000000000000000000000000000000, [1514, 1516, 1521, 1529]), (0x8000000000000000000000000000000000, [1514, 1516, 1530, 1531]), (0x300000000000000200000000000000000000000000000100020000000000000100000020200000000000000000000000000000000000000000000100000200200000040000000000000204, [1514, 1516, 1530, 1535]), (0x200000200000000000000000000000000000000000000000000000000, [1514, 1517, 1522, 1530]), (0x100000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1525, 1530]), (0x2000000000000000000000000000000000000000000000000000200000000000000000000, [1514, 1517, 1531, 1536]), (0x40000000000040040000000000040000000000000000001000000000200000000000000000000000000000000000000000000000000000000000040000000000000000000000000000, [1514, 1518, 1519, 1530]), (0x10000, [1514, 1518, 1519, 1531]), (0x10000000000000000000000000, [1514, 1518, 1520, 1531]), (0x100000000000000000000000000000000000000000000000008040000000020000000000000000000000000000000000001000000000008000000000000000000000000000000000000000000000000, [1514, 1518, 1525, 1530]), (0x2000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1518, 1526, 1531]), (0x20000000000, [1514, 1518, 1531, 1536]), (0x400000000000000000000000000000000000000000000000, [1514, 1519, 1520, 1528, 1530]), (0x8000000040000000000000000000000000000000000000000000000000000000040000000000004000000040040000000, [1514, 1519, 1521, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1521, 1532]), (0x40000000000000000000000000000000000000000000000000000000000000000000080008000200200000000008000020000000000000000000000000000000000002000000000, [1514, 1519, 1523, 1530]), (0x40000000000000000001000000000000000000000000000000000000000000000000000000000010000000000000000000000000060000000000000000000, [1514, 1519, 1526, 1530]), (0x400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1530, 1531]), (0x4000000000000000, [1514, 1519, 1531, 1536]), (0x1000000000000000000000000000000000008000, [1514, 1522, 1529, 1530]), (0x8000040000000400000000000008000000000000000000200000000000000000000000000000000000000000000000200000000080000000000000080000000000000, [1514, 1523, 1525, 1530]), (0x8000008000000000000000000000000000000000000000000000008008000000000000000000000000000000000000000000, [1514, 1523, 1530, 1531]), (0x10000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1524, 1526, 1531]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1525, 1526, 1530]), (0x400000000000000000000, [1514, 1525, 1529, 1530]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1525, 1530, 1531]), (0x800008000000000000000000000000000000000000000000000000000010000000010000000000, [1514, 1525, 1530, 1532]), (0x1000000000000000000001000000000000000000000, [1514, 1527, 1529, 1534]), (0x100000000000000000000000000000000000000000000000000, [1514, 1528, 1529, 1530]), (0x400000000000000000020000004000000000000000000000000000004000020000000, [1514, 1529, 1531, 1536]), (0x1000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1516, 1529, 1534]), (0x4000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000, [1515, 1517, 1522, 1530]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1519, 1529]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1515, 1518, 1523, 1531]), (0x1000000010000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1525, 1530]), (0x400000000000000000000000006000000000000200010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1526, 1531]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400, [1515, 1518, 1529, 1534]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1518, 1531, 1533]), (0x100000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1520, 1531]), (0x1000000000000000000000000000400000000000000000000000000000000004080002000000400000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1523, 1530]), (0x2000000080000000000000000000010000000000000080400000000000000000080080000004000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1526, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1529, 1531]), (0x1000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1519, 1529, 1534]), (0x400000000000000000000000000000000000000000020000000000000000000000000000000, [1515, 1519, 1530, 1531]), (0x10000000000000000000000000000000000000000000000000000000, [1515, 1519, 1531, 1532]), (0x10000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1524, 1531]), (0x400000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1527, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1520, 1528, 1531]), (0x200000000000004000000000000008000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000, [1515, 1523, 1530, 1535]), (0x20000010000000000000000000000000400000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000, [1515, 1524, 1526, 1531]), (0x10000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1526, 1527, 1531]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1526, 1531, 1533]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1528, 1529, 1530]), (0x2000000001000000000000000008000000020104010002000080400004000000000000020000000104000040000000000220020100000000400000000000000000000004000200000100000000000, [1515, 1528, 1530, 1535]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000, [1515, 1529, 1530, 1531]), (0x100000000000000000000000000000, [1515, 1529, 1530, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000002000000000000000, [1516, 1517, 1525, 1530]), (0x200000000000000200000200002002000000002000002000000200000000000000000000000000000000240000000000002000008000001200041000, [1516, 1517, 1530]), (0x2002200000000000000000000000000000000000000000000000000001000000100000000000000000000000000000000000000000000000001000000000000000000000000000000, [1516, 1517, 1530, 1535]), (0x10000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000004400000000, [1516, 1519, 1526, 1530]), (0x40000000000000000000000000, [1516, 1519, 1527, 1532]), (0x22000000002000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, [1516, 1519, 1530, 1535]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1520, 1530, 1535]), (0x2000000000000000000000000000000000000000020000000000000000000000000000, [1516, 1523, 1525, 1530]), (0x8000200000000000000000000000008000000, [1516, 1523, 1530]), (0x200000000000, [1516, 1523, 1530, 1535]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1526, 1530, 1535]), (0x20000000000000000010000000000000000, [1516, 1529, 1531, 1536]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400000000000000000000000000000000000000000, [1517, 1518, 1519, 1530]), (0x20000000000000000000000000000000000000000, [1517, 1518, 1522, 1530]), (0x400000010000000014000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1518, 1531]), (0x1000000000000000000000000000000000000000000000000, [1517, 1518, 1531, 1536]), (0x40000000040000000000000000000000000000000000000000000000000000000000000000000, [1517, 1519, 1523, 1530]), (0x1000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1519, 1524, 1530]), (0x400000000000000000000000000000000000000000000000000, [1517, 1519, 1526, 1530]), (0x400000000000000000000000, [1517, 1520, 1521, 1531]), (0x400000000000000, [1517, 1520, 1531, 1536]), (0x4000000000000000000000000000, [1517, 1522, 1530, 1535]), (0x80000, [1517, 1523, 1524, 1530]), (0x200000000000000000000000000000000000080000000000000000, [1517, 1523, 1525, 1530]), (0x400000000000000000000000000000000000000000000000000000000, [1517, 1524, 1529, 1530]), (0x1000000000000000000000000000000400000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1524, 1531]), (0x40000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000, [1517, 1525, 1529, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000200000, [1517, 1527, 1529, 1530]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1517, 1528, 1529, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000000000000, [1517, 1529, 1530, 1534]), (0x4000000000000000000000000000000000424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1520, 1531]), (0x100000000000000000000000000000000000, [1518, 1519, 1521, 1530]), (0x2000000000000000000000000000000000000004000000000000000000000000, [1518, 1519, 1523, 1530]), (0x4000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1527, 1530]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1530, 1531]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1530, 1535]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1519, 1531, 1532]), (0x2, [1518, 1519, 1532]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [1518, 1520, 1529, 1531]), (0x40000000000000000000000000000000000000000000000000, [1518, 1521, 1525, 1530]), (0x10000000000000000000000000000, [1518, 1521, 1529, 1534]), (0x40000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000, [1518, 1522, 1530, 1535]), (0x2000000000000000000000000000000000000000000000800000000000000, [1518, 1523, 1525, 1530]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1524, 1526, 1531]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1524, 1531, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1518, 1525, 1528, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000002000000000000000000000000, [1518, 1528, 1530, 1535]), (0x20000000400000000004000000000000000014000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000, [1518, 1530, 1531, 1535]), (0x100000040000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1521, 1530]), (0x400000000000000000000000000000000000, [1519, 1520, 1524, 1531]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1526, 1530]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1527, 1530]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1520, 1530, 1533]), (0x4000000000000000004000000000000000000000000000000000, [1519, 1520, 1531, 1532]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000, [1519, 1521, 1526, 1530]), (0x80000000000000000000000000000000000000000000000000000, [1519, 1522, 1526, 1531]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1522, 1530, 1535]), (0x400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1523, 1525, 1530]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1523, 1530, 1535]), (0x401000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000400000, [1519, 1524, 1529]), (0x400000000000000000400000002000000000000000000000000000000000000000000000, [1519, 1525, 1530, 1532]), (0x20000000000000000000000000000000000000000000000000000000000000000000, [1519, 1525, 1531, 1532]), (0x400000000000000000000000000000000000000, [1519, 1526, 1527, 1531]), (0x40000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000, [1519, 1528, 1530, 1535]), (0x400000000000000000000000000000000400000000000000001000000000000000, [1519, 1529, 1530, 1531]), (0x4000000000000000000000000020800000000000000000000000000000000000000000000000000000000000, [1519, 1529, 1531, 1536]), (0x40000000000000000000000000000000000000, [1519, 1530, 1531, 1532]), (0x500000000000000000000000000000001000000000000000000004000000000000000000000000000000000000000000000002000000000000, [1519, 1530, 1531, 1535]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1519, 1530, 1533, 1535]), (0x10000000000000000000000000000000, [1520, 1521, 1529, 1534]), (0x1004000000000000008000000000000008000000000000000800000008000000200000020008040002000020024008040000090803010000040000010000012004400000000000000050000002100040, [1520, 1525, 1530]), (0x100000000000000000000000000000000000000000000000000000000, [1520, 1527, 1534]), (0x400000000000000000000000000, [1520, 1529, 1534, 1536]), (0x40000000000000000000000000000000000000000000, [1521, 1525, 1530, 1531]), (0x4000000000000020000000000000000000000002000000000000000000002000000000000000000004000400000000010000010000000000000000000000000400000000000004000, [1521, 1526, 1531]), (0x8, [1521, 1530, 1531, 1535]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1522, 1531, 1532, 1533]), (0x20000000000000000000000000, [1523, 1526, 1530, 1531]), (0x80, [1523, 1526, 1530, 1535]), (0x8000000000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1528, 1530, 1535]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1530, 1531, 1535]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1524, 1528, 1530, 1535]), (0x1000000008000000000000000000000000000, [1524, 1529, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1525, 1526, 1527, 1530]), (0x800000000000000000000000000000000000000000000, [1525, 1526, 1530, 1534]), (0x800000000000000000, [1525, 1529, 1531, 1536]), (0x4a588a2d2a4a09089a0d1e0000a2080930900a82821980000062020002100010820120900044120840008800800800020100000000860000900000104920800808003809070909120228880900820130, [1525, 1530, 1535]), (0x1000000000000000080000000001004000800004000800010080080000000000002000001000010002800, [1526, 1531, 1536])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs21 :
    Inputs 5443200000 840 196 1080000 978581 0 1 need21 base21 gridL21 gridH21 panels21 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows21 : panels21.ok gridL21.out gridH21.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected21 : Needed14_21 :=
  bands doneL21 doneH21 inputs21 rows21
    (xs := needed14_21) (by decide +kernel)

end SunCheck14
end

-- LocalK14R022
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need22 : Fin 14 → ℕ := ![143, 11, 891, 1, 5120, 27, 7, 1, 27, 5, 1, 891, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base22 : Fin 14 → ℕ := ![143, 7040, 891, 1, 5120, 17280, 4480, 1, 17280, 640, 1, 891, 56320, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels22 : Panels := ⟨1, 640, 967680, [], subDigits 0x4 14024 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1000000100000004000000080040080000000000080000000000000000000000000000000000000084000800000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1516]), (0x20000000000000000800000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1517]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1514, 1528]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1517]), (0x400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1516, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1517, 1518]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1519, 1526]), (0x800000002000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1529, 1535]), (0x1880000089010000000001200000000001010000002000000200030004000080090210002000000080000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1516]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1515, 1528]), (0x80000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1516, 1517]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1517, 1528]), (0x800000000000000000000000000080000000000000000000008000400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1519, 1535]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1514, 1520, 1526]), (0x40040100000000020000000000002000000000000000010000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1517]), (0x2000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1532]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1515, 1516, 1535]), (0x80000000000002000000200400000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1517, 1518]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1518, 1532]), (0x4d4470d03d4106091c4078d1219600115751c401554e11416110464380553450010641001650402000404080402000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1523, 1532]), (0x12040402024002412405040000444000000106000004000404100401000102041000042000010000110510010000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1516, 1526]), (0x80000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1518, 1519]), (0x1000002000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1519, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1517, 1519, 1528]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1519, 1523, 1526]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1525, 1529]), (0x80000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1534, 1535]), (0x240004108000008c000010000000008000800000000000800000, [1513, 1514, 1515, 1518]), (0x1000000000000000080000000000000000000000000000004000000200002008000000000000008001001088000000000000000000, [1513, 1514, 1515, 1519]), (0x20000000000000000000000, [1513, 1514, 1516, 1518]), (0x200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1516, 1528]), (0x40000000000000000000000000000000, [1513, 1514, 1516, 1530]), (0x8, [1513, 1514, 1518, 1519]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1514, 1519, 1521]), (0x20000000000000000, [1513, 1514, 1519, 1533]), (0x800000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000040, [1513, 1514, 1521, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000, [1513, 1515, 1516, 1517]), (0x40000000000000000000000000000000000000800000000000000000000000000000000000000000040000000000000000000000000000, [1513, 1515, 1516, 1529]), (0x800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000004000020000000000000000000000800000000000, [1513, 1515, 1517, 1519]), (0x800000000000000000000000000000000000000000000000, [1513, 1515, 1518, 1529]), (0x20000000000000000000000000000000000000000000000, [1513, 1515, 1523, 1529]), (0x20000000000000000000000000000000000000, [1513, 1515, 1528, 1529]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1513, 1517, 1527]), (0x20000000000000000000, [1513, 1526, 1530]), (0x40000000000000000000200000000080000000000000000000000000000000000000000000000000200000000080000000000000000000000000, [1514, 1515, 1516, 1518]), (0x201001040200008000000000081000000000000000000000000080000000000000000000000080004000, [1514, 1515, 1516, 1519]), (0x4000000000000000000000000000000000000000000002000000000000000000000000000000000000000, [1514, 1515, 1516, 1530]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1516, 1535]), (0x8008000000000000000008000000000000000000000000000000000000000000000000000000, [1514, 1515, 1517, 1519]), (0x20000000020000000000000000000000000000000000000004000000000000001000000000000000008000100000001000, [1514, 1515, 1517, 1528]), (0x80000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1521]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1519, 1530]), (0x8000000000000000000000000000000000000000000000000080000000020000000000000000000000000000200000000000000000000000000000, [1514, 1515, 1521, 1528]), (0x20000000000000000000008000000000000000000000000000000000000000000000000000000000000000000020000000000000000100400000000000000000000004000000000020000000000, [1514, 1515, 1528, 1530]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1519, 1533]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1522, 1528]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1523, 1528]), (0x40000000000000, [1514, 1516, 1525, 1528]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1527, 1532]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1516, 1528, 1530]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1518, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1517, 1528, 1533]), (0x400000000040010200000400c0a00100021008000000000880100000008120848918001041001c4318913b040295081151088141050d5149c0010a14505000514456810d1001518593, [1514, 1518, 1522]), (0x80000800100000020800000020800008800000000000200800080002020004000022904800000000000000160004402000800c00024000400000001000100000000000200000082810406620042000, [1514, 1518, 1528]), (0x8200000000000000080000000000100000000000000000000100000000104000200000000008004080002000408000010012400000000002812800002002000002000000000000, [1514, 1518, 1534]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1519, 1521, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1524, 1525, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000, [1515, 1516, 1517, 1519]), (0x900000000104000000000000100000008000000800, [1515, 1516, 1517, 1520]), (0x400800000000020000000004000200010000000000010000000000000000002000000000000000000000000000000000, [1515, 1516, 1518, 1529]), (0x8000000000000000000000020000000000000000000000000000000000020000002000000000000000000020000, [1515, 1516, 1522, 1529]), (0x10000000000000000000000000000000000000000000000000000000000, [1515, 1516, 1526, 1528]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000, [1515, 1516, 1529, 1531]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1517, 1520, 1534]), (0x800000000000000000000000000000000000000000000000000, [1515, 1517, 1524, 1529]), (0x2000000000000000000000000000000000000000000000000000000, [1515, 1517, 1526, 1529]), (0x20000000000000000000000000000000000000000, [1515, 1517, 1529, 1530]), (0x200000000000000000000000000000000000080000000000000000002080000000040000000004000000002040000000005001003400080048042080008008000041008d0100010104000100000000, [1515, 1519, 1523]), (0x2000000000000000000000000000000000000000000000000, [1515, 1519, 1524, 1526]), (0x2000220200000000000200000000000000800000000000000240000000000000a40e00208060000020200220080202000608100200000400200020000018080200, [1515, 1519, 1529]), (0x1000000000000000000000000000000000000000002000000110000000000000000000000000000000040000000008000000000000000000000000, [1515, 1519, 1535]), (0x800000000, [1515, 1520, 1521, 1522]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1515, 1523, 1533, 1534]), (0x4000000000000000000000004, [1515, 1528, 1532]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1516, 1517, 1525, 1530]), (0x8000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200000000000, [1516, 1529, 1533]), (0x800000000000000000000000000000000000000000000000000000, [1517, 1518, 1528, 1530]), (0x20000000000000000000000000, [1518, 1520, 1522, 1529]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000, [1519, 1523, 1527]), (0x800000000000000000000, [1519, 1523, 1533]), (0x4000000000000000000, [1520, 1524, 1528]), (0x2000000, [1520, 1524, 1534]), (0x200020, [1521, 1525, 1529]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1522, 1526, 1527, 1528]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1523, 1527, 1531]), (0x40000000, [1524, 1528, 1532]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1529, 1533, 1534])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs22 :
    Inputs 5443200000 840 316 1080000 985256 0 1 need22 base22 gridL22 gridH22 panels22 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows22 : panels22.ok gridL22.out gridH22.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected22 : Needed14_22 :=
  bands doneL22 doneH22 inputs22 rows22
    (xs := needed14_22) (by decide +kernel)

end SunCheck14
end

-- LocalK14R023
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need23 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base23 : Fin 14 → ℕ := ![77220, 41580, 17820, 2700, 1024, 540, 1, 1, 18900, 1, 1, 17820, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels23 : Panels := ⟨1, 540, 8478, [], subDigits 0x2 9456 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1001000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [15, 16, 18, 19, 20, 22, 23]), (0x1000000000000000000000000000000000000000000000000000000000000000000, [16, 17, 18, 19, 21, 22, 23, 25]), (0xffffffffeffefffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [16, 18, 19, 20, 21, 22, 23, 25])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs23 :
    Inputs 5443200000 840 412 1080000 621011 6 0 need23 base23 gridL23 gridH23 panels23 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows23 : panels23.ok gridL23.out gridH23.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected23 : Needed14_23 :=
  bands doneL23 doneH23 inputs23 rows23
    (xs := needed14_23) (by decide +kernel)

end SunCheck14
end

-- LocalK14R024
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need24 : Fin 14 → ℕ := ![143, 11264, 891, 1, 35, 27, 1, 1, 27, 5120, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base24 : Fin 14 → ℕ := ![77220, 11264, 17820, 1, 3780, 540, 1, 1, 540, 5120, 1, 6237, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels24 : Panels := ⟨1, 540, 3405, [], subDigits 0x4 20068 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffbffffdfffffffffdffff5ffdf6db4000000000000006de7fffdfffffffc000000009b8000000000000000000000000000000000000000000, [6, 7, 8, 11, 13, 14, 16, 19]), (0x20000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000, [6, 7, 10, 12, 13, 14, 15, 18, 19]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 8, 10, 11, 13, 14, 16, 19]), (0x20000000000000000000000000100000000000000000000000000000000000000000, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (0x20000a0000924bffffbfffffffff9018000000000003ffffffff647effffffffffffffffffdffffffff7dffffdf7df7e2, [7, 8, 10, 11, 13, 14, 16, 19]), (0x20000000004000000000000000000000000000000000000000000000000000000000000000000000000000800, [7, 9, 12, 14, 17, 18, 20]), (0x20000000082000020820000, [8, 10, 11, 12, 13, 14, 16, 19]), (0x1d, [8, 10, 11, 12, 13, 16, 21])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs24 :
    Inputs 5443200000 840 31 1080000 1258897 3 0 need24 base24 gridL24 gridH24 panels24 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows24 : panels24.ok gridL24.out gridH24.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected24 : Needed14_24 :=
  bands doneL24 doneH24 inputs24 rows24
    (xs := needed14_24) (by decide +kernel)

end SunCheck14
end

-- LocalK14R025
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need25 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 25, 256, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base25 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 3780, 2700, 34560, 540, 1, 1, 89100, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels25 : Panels := ⟨1, 540, 900180, [], subDigits 0x2 16236 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs25 :
    Inputs 5443200000 840 289 1080000 1329589 0 1 need25 base25 gridL25 gridH25 panels25 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows25 : panels25.ok gridL25.out gridH25.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected25 : Needed14_25 :=
  bands doneL25 doneH25 inputs25 rows25
    (xs := needed14_25) (by decide +kernel)

end SunCheck14
end

-- LocalK14R026
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need26 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 27, 175, 256, 27, 1, 1, 22275, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base26 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 540, 18900, 34560, 540, 1, 1, 89100, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels26 : Panels := ⟨1, 540, 886680, [], subDigits 0x2 15712 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9400000000000000000000, [1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663]), (0x6bffffffffffffffffffff, [1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1663, 1664])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs26 :
    Inputs 5443200000 840 169 1080000 1420951 0 1 need26 base26 gridL26 gridH26 panels26 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows26 : panels26.ok gridL26.out gridH26.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected26 : Needed14_26 :=
  bands doneL26 doneH26 inputs26 rows26
    (xs := needed14_26) (by decide +kernel)

end SunCheck14
end

-- LocalK14R027
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need27 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 189, 256, 25, 27, 1, 1, 891, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base27 : Fin 14 → ℕ := ![143, 5940, 89100, 1, 1, 3780, 34560, 2700, 540, 1, 1, 17820, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels27 : Panels := ⟨1, 540, 922320, [], subDigits 0x1 17028 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1709, 1710, 1711, 1712, 1713, 1714, 1715, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs27 :
    Inputs 5443200000 840 58 1080000 654625 0 1 need27 base27 gridL27 gridH27 panels27 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows27 : panels27.ok gridL27.out gridH27.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected27 : Needed14_27 :=
  bands doneL27 doneH27 inputs27 rows27
    (xs := needed14_27) (by decide +kernel)

end SunCheck14
end

-- LocalK14R028
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need28 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 25, 1792, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base28 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 540, 2700, 1792, 540, 1, 1, 89100, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels28 : Panels := ⟨1, 540, 929340, [], subDigits 0x4 19948 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffff7ffffffffffffdffffff7ffffffff7ffde618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1723, 1724, 1725, 1726, 1727, 1729, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x8000000000000000000080000000080021967ffffffdf7fffffffffffeffffffff7ffffffff7ffffffffffffdffff7ffcffff60d00c20e30800000000000000, [1723, 1724, 1725, 1726, 1727, 1730, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1723, 1724, 1725, 1726, 1727, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752]), (0x300001f0ff3d71c75ffff7df7fffdff, [1724, 1725, 1726, 1727, 1728, 1730, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753]), (0x80000000208000000000001000000008000000008000000000000200008000000080200008008200008208000200, [1724, 1725, 1726, 1727, 1728, 1732, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs28 :
    Inputs 5443200000 840 49 1080000 1154369 0 1 need28 base28 gridL28 gridH28 panels28 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows28 : panels28.ok gridL28.out gridH28.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected28 : Needed14_28 :=
  bands doneL28 doneH28 inputs28 rows28
    (xs := needed14_28) (by decide +kernel)

end SunCheck14
end

-- LocalK14R029
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need29 : Fin 14 → ℕ := ![143, 11, 891, 25, 1, 27, 7, 256, 675, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base29 : Fin 14 → ℕ := ![143, 11, 17820, 2700, 4, 540, 3780, 34560, 2700, 1, 1, 17820, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels29 : Panels := ⟨1, 540, 1947252, [], subDigits 0x4 17948 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3607, 3608, 3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616, 3618, 3619, 3620, 3621, 3623, 3627, 3628, 3629, 3630, 3631, 3632])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs29 :
    Inputs 5443200000 840 337 1080000 854151 0 2 need29 base29 gridL29 gridH29 panels29 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows29 : panels29.ok gridL29.out gridH29.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected29 : Needed14_29 :=
  bands doneL29 doneH29 inputs29 rows29
    (xs := needed14_29) (by decide +kernel)

end SunCheck14
end

-- LocalK14R030
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need30 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 256, 25, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base30 : Fin 14 → ℕ := ![143, 7040, 22275, 1, 4480, 17280, 1280, 3200, 17280, 1, 1, 6237, 35200, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels30 : Panels := ⟨1, 640, 964480, [], subDigits 0x8 16136 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1511, 1518, 1522, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1513, 1514, 1517, 1519, 1520]), (0x4000040420010000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1517, 1519, 1520, 1522, 1524]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1511, 1514, 1516, 1520, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1512, 1514, 1515, 1521]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1512, 1514, 1516, 1520, 1524]), (0x4000000000000000000000100000000800000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1513, 1514, 1518, 1521]), (0x80000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1518, 1520, 1524, 1525]), (0x402000410000000002410042400020014000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1511, 1517, 1519, 1520, 1522, 1524]), (0x8000000000000000400000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1512, 1514, 1517, 1519, 1520]), (0x2000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1512, 1517, 1519, 1520, 1522, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1517, 1519, 1520, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1514, 1516, 1517, 1519]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1515, 1516, 1517, 1520]), (0x800000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1512, 1516, 1518, 1520]), (0x4000000000000000000004000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1513, 1514, 1518, 1521]), (0x100000000000000000000000000000200000000000100000000000000000200000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1514, 1515, 1520, 1523]), (0x4000040040180001000000000040100001010000800000010000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1517, 1519, 1520, 1522, 1524]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1511, 1514, 1515, 1520, 1525]), (0x40000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1513, 1516, 1517, 1519, 1520]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1514, 1516, 1517, 1519, 1520]), (0x400000000000000000000000000000000000000040000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1513, 1514, 1517, 1519, 1520, 1524]), (0x8000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1514, 1516, 1518, 1520, 1521, 1522]), (0x1000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1514, 1517, 1519, 1520, 1522, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x40800001000040040160020000000048000200000000000002110000000001000000000010000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1514, 1518, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1511, 1512, 1515, 1517, 1519, 1520]), (0x100000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1513, 1514, 1518, 1521]), (0x100000200000200000000000000020200025108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1514, 1516, 1518, 1520]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1514, 1519, 1520, 1523]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1512, 1515, 1516, 1517, 1520, 1521]), (0x20000000004000000000000000100000000000000000000010000000400000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1513, 1517, 1519, 1520, 1522, 1524]), (0x4000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1515, 1516, 1521, 1523]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1518, 1520, 1521, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1515, 1516, 1517, 1519, 1520, 1522, 1523]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1511, 1512, 1513, 1514, 1517, 1519, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1511, 1512, 1514, 1518, 1519, 1521]), (0x800000000000000000000001000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1514, 1517, 1519, 1520]), (0x4000000000000000000000000400000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1514, 1517, 1519, 1520, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1516, 1517, 1519, 1520, 1524]), (0x40000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1513, 1518, 1519, 1521, 1523]), (0x800000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1514, 1516, 1519, 1521, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1516, 1517, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1517, 1518, 1520, 1521, 1522]), (0x10000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1514, 1517, 1519, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1516, 1517, 1519, 1520, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1518, 1520, 1523, 1525]), (0x100000000000000000000000000000000, [1508, 1509, 1510, 1513, 1514, 1516, 1521, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1513, 1515, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1515, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1516, 1518, 1519, 1520]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1512, 1513, 1514, 1516, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1512, 1513, 1515, 1520, 1521, 1525]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000000000040000000000000000000000000000000000, [1508, 1509, 1513, 1514, 1516, 1518, 1525]), (0x2000000000080000000000000000100000000000000000200020000000101000004800040004004205d42000940005000505104005600044204040200010201021000200001001c000040040600000, [1508, 1509, 1513, 1515, 1518, 1520, 1521]), (0x80000000080002000000000000000000000000000000000000000000400000000000000080000040000000000008080040000000000000010080400000080002000000000000000000, [1508, 1509, 1513, 1515, 1518, 1520, 1522]), (0x80000, [1508, 1509, 1513, 1516, 1518, 1519, 1524]), (0x80000000000080100000000000000000000000000000000000000000000000010000200004002000002003000000000000000000000080000080000000001000000000000004000000000000, [1508, 1509, 1513, 1518, 1519, 1520, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1511, 1513, 1515, 1517, 1524]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1517, 1519, 1520, 1524]), (0x80000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1517, 1520, 1522]), (0x20000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1518, 1519, 1521]), (0x800000000000000000000000000000000000000000000000000, [1508, 1510, 1513, 1515, 1519, 1521, 1522]), (0x80000000, [1508, 1510, 1514, 1515, 1516, 1518, 1521, 1522, 1523]), (0x40000000000000000000000, [1508, 1511, 1512, 1513, 1514, 1516, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000, [1508, 1511, 1512, 1514, 1515, 1517, 1519, 1521]), (0x100008000800000000000000008100010000000000200000000000000008000000200, [1508, 1511, 1512, 1514, 1515, 1519, 1520, 1521]), (0x1000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1512, 1514, 1516, 1519, 1520, 1521]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1513, 1514, 1515, 1516, 1518, 1520]), (0x400000000000000000000400000000000000000000000000000000000000, [1508, 1511, 1513, 1515, 1516, 1517, 1519, 1524]), (0x10000000000000000000000000000000000000400000000000000000000000000000000000, [1508, 1512, 1513, 1515, 1516, 1517, 1519, 1524]), (0x800000000000800000000000000000000000000004000000000000000000000000000000000000082000000000000000000000000000004000040000000000000000000000000000, [1508, 1512, 1513, 1515, 1519, 1520, 1522]), (0x10000090200000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000002000100000000000000000000000010, [1508, 1512, 1513, 1518, 1519, 1520, 1522]), (0x100000000000000000000000000000000000000000000000000000000000000000000001, [1508, 1512, 1514, 1515, 1518, 1519, 1520, 1521]), (0x20000020000020002a00000000000000000200808000004000000400000002014000003526400800002400a3040051000e734a000062a111124416e00082c8040154174c0400010114804054484, [1508, 1513, 1514, 1515, 1518, 1520, 1521]), (0x820000000000000200000000000000000000000000000000000000020a0000000081000400000000000400000400000000000000000000000002, [1508, 1513, 1514, 1515, 1518, 1520, 1522]), (0x2000100000000000000000000000000000004000000000000000000, [1508, 1513, 1514, 1515, 1519, 1520, 1522]), (0x2000000000000000000000000000, [1508, 1513, 1514, 1517, 1519, 1520, 1521, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1514, 1519, 1520, 1522, 1524]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1515, 1517, 1518, 1520, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000100000000000000100004004000100020000000000000000000000000000000000000000000000000000000000000, [1508, 1513, 1515, 1518, 1519, 1520, 1521]), (0x400000000004000000000000000000000000000002000000000000, [1508, 1513, 1517, 1518, 1519, 1520, 1522]), (0x400000000, [1508, 1514, 1515, 1518, 1519, 1520, 1521, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x200001000000000000000000000000000000000000000000000000000000000000001000000000000000040200001001000000000008001001001020000000001040200201010000000, [1509, 1510, 1511, 1512, 1514, 1516, 1519, 1521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1513, 1514, 1515, 1518, 1520]), (0x8000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1514, 1516, 1517, 1519, 1521]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000, [1509, 1510, 1511, 1514, 1516, 1518, 1521]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1513, 1515, 1517, 1519, 1523]), (0x8000000000000000001000000000000000004000001000001000000020000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1513, 1515, 1518, 1520, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1514, 1515, 1517, 1518, 1520]), (0x8000000000000000008000000000000000000002000000000000000000000000000000000000000100000000040000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1514, 1516, 1521, 1522]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1515, 1518, 1519, 1520, 1522]), (0x20000000000200000000000000020000000000000000000000000000000000000000000000000000000000000040000000000040000000000000, [1509, 1510, 1514, 1516, 1517, 1518, 1519, 1521]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1514, 1516, 1517, 1518, 1520, 1521]), (0x20000000000000000000000000000000000000000000000000000, [1509, 1511, 1512, 1513, 1514, 1516, 1521, 1522]), (0x1000000000000000000000000000000000200000000000000000000000400000000000000, [1509, 1511, 1512, 1514, 1516, 1519, 1521, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1512, 1515, 1516, 1520, 1521, 1522, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1513, 1514, 1515, 1516, 1518, 1525]), (0x1000000, [1509, 1511, 1514, 1515, 1516, 1519, 1521, 1522]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1516, 1518, 1519, 1521, 1522]), (0x8000000000000000000000000008000000000000000000, [1509, 1511, 1514, 1516, 1518, 1521, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1513, 1514, 1516, 1520, 1522]), (0x20000000000, [1509, 1512, 1513, 1515, 1517, 1518, 1520, 1521, 1523]), (0x1000008800000000200000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1509, 1512, 1513, 1516, 1518, 1520, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1515, 1516, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1516, 1518, 1521, 1522, 1525]), (0x8000040000000000800000000000000000000000000000000000000000000000000000000900000000000080000000000000000001001000000000000, [1509, 1513, 1514, 1516, 1520, 1522, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1513, 1514, 1517, 1518, 1521, 1525]), (0x40, [1509, 1514, 1515, 1516, 1518, 1519, 1521, 1522]), (0x8, [1509, 1514, 1518, 1519, 1520, 1521, 1523]), (0x80000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000100000000000000, [1510, 1511, 1512, 1513, 1514, 1515, 1518, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100, [1510, 1511, 1512, 1513, 1516, 1518, 1520]), (0x8000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1514, 1515, 1516, 1518, 1521]), (0x4000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1514, 1515, 1516, 1519, 1521]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1512, 1515, 1517, 1518, 1520, 1522]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000, [1510, 1511, 1513, 1514, 1515, 1516, 1518, 1520]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1513, 1514, 1516, 1517, 1518, 1520]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1513, 1515, 1518, 1519, 1520, 1522]), (0x20000000000000, [1510, 1511, 1514, 1515, 1516, 1518, 1519, 1522]), (0x20000000, [1510, 1511, 1514, 1515, 1517, 1522, 1523]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1514, 1516, 1520, 1522, 1523, 1524]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1511, 1515, 1516, 1517, 1519, 1522, 1523]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1514, 1515, 1517, 1518, 1520]), (0x21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1515, 1518, 1519, 1520, 1522]), (0x100000000000000000000, [1510, 1513, 1514, 1515, 1517, 1520, 1521, 1523]), (0x500000000000000000000400000000000004000100000100030014800000000000040000000000000000000000000800000, [1510, 1513, 1514, 1515, 1517, 1521, 1524]), (0x8000120220001a00000000080420288282a00410101020020000a02294a84a001402248000008a00220100800008000808000000008000000022830800820000108088000a20920808400102121000, [1510, 1513, 1514, 1515, 1518, 1520, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1513, 1514, 1517, 1518, 1520, 1521, 1523]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1513, 1515, 1516, 1518, 1519, 1520, 1522]), (0x8000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1515, 1517, 1519, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1516, 1518, 1523, 1525]), (0x80000000000000000000000000000000000000000, [1511, 1512, 1513, 1515, 1516, 1517, 1519, 1524]), (0x80000000000000, [1511, 1512, 1513, 1516, 1517, 1520, 1522]), (0x8000000000000000000000000000000000, [1511, 1512, 1513, 1516, 1518, 1519, 1520]), (0xa00000000000000000000000, [1511, 1512, 1514, 1515, 1516, 1517, 1519, 1521]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1514, 1515, 1518, 1519, 1522]), (0x20000000000000000000000, [1511, 1513, 1514, 1515, 1516, 1518, 1520, 1524]), (0x200000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1514, 1516, 1517, 1518, 1519, 1520, 1521]), (0x2000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1516, 1518, 1519, 1520, 1524]), (0x200000000000000000000000000000000000000000000, [1511, 1514, 1515, 1516, 1518, 1519, 1521, 1522]), (0x8000000, [1511, 1514, 1515, 1516, 1518, 1521, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1514, 1515, 1516, 1518, 1522, 1525]), (0x200000000800000000000000000000000000000000000000000000000000000000000008000, [1511, 1514, 1515, 1516, 1519, 1521, 1523]), (0x200000000000000000000000000000000000, [1511, 1514, 1516, 1518, 1520, 1521, 1522, 1524]), (0x1000000008000000001000000000000000000000001000000000000010000000000000000001000000000000000000000000000000200000000001000000000080000100000002000000200002020, [1512, 1513, 1514, 1515, 1518, 1520, 1522]), (0x800, [1512, 1513, 1514, 1515, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1516, 1517, 1519, 1520, 1521]), (0x80000000000000000, [1512, 1513, 1515, 1516, 1517, 1519, 1520, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1513, 1515, 1516, 1518, 1521, 1523, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000, [1512, 1513, 1515, 1516, 1519, 1520, 1523]), (0x8000000000000000000000, [1512, 1514, 1515, 1517, 1518, 1519, 1521, 1525]), (0x800000000000000002000000000, [1513, 1514, 1515, 1518, 1520, 1521, 1522]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1514, 1515, 1516, 1518, 1519, 1521, 1522, 1524])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs30 :
    Inputs 5443200000 840 178 1080000 817118 0 1 need30 base30 gridL30 gridH30 panels30 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows30 : panels30.ok gridL30.out gridH30.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected30 : Needed14_30 :=
  bands doneL30 doneH30 inputs30 rows30
    (xs := needed14_30) (by decide +kernel)

end SunCheck14
end

-- LocalK14R031
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need31 : Fin 14 → ℕ := ![25025, 11, 891, 1, 1, 675, 1, 1792, 27, 1, 25, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base31 : Fin 14 → ℕ := ![25025, 5940, 17820, 1, 1, 2700, 1, 1792, 540, 1, 2700, 17820, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels31 : Panels := ⟨1, 540, 1001808, [], subDigits 0x1 21884 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffdff5fffffffffffffffffffffffdfffffdf7ff7fffdfffffdfffffffffffffffffff7ffffff7fffffff7fffffffffdffffffffffffffffffffffff, [1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872]), (0x200a000000000000000000000002000002080080002000002000000000000000000080000008000000080000000002000000000000000000000000, [1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs31 :
    Inputs 5443200000 840 385 1080000 368125 3 1 need31 base31 gridL31 gridH31 panels31 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows31 : panels31.ok gridL31.out gridH31.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected31 : Needed14_31 :=
  bands doneL31 doneH31 inputs31 rows31
    (xs := needed14_31) (by decide +kernel)

end SunCheck14
end

-- LocalK14R032
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need32 : Fin 14 → ℕ := ![143, 11, 22275, 7, 1, 27, 1, 6400, 27, 1, 7, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base32 : Fin 14 → ℕ := ![143, 7040, 22275, 4480, 1, 17280, 1, 6400, 17280, 1, 4480, 891, 35200, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels32 : Panels := ⟨1, 640, 963200, [], subDigits 0x1 16568 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1508, 1511, 1512, 1514, 1518, 1522]), (0x400000000000000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1508, 1511, 1514, 1517, 1521, 1522]), (0x2002080000000000000000000000000001480010100000000000000000000000000000000000000000000000, [1505, 1506, 1507, 1514, 1518, 1522, 1524, 1527]), (0x80000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1509, 1511, 1520, 1521, 1522, 1525]), (0x100000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1511, 1513, 1514, 1519, 1521, 1522]), (0x6000002800000000000000002802000000000000000000000000000000000000000000000000, [1505, 1506, 1508, 1518, 1519, 1521, 1522, 1523]), (0x10020100200000098002000002002008000080082c00100000000000000000000000000000000000000000, [1505, 1506, 1512, 1514, 1517, 1519, 1522, 1525]), (0x80400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1514, 1516, 1517, 1518, 1526, 1528]), (0x400000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1514, 1517, 1521, 1522, 1527]), (0x80080000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1506, 1513, 1518, 1519, 1521, 1522, 1523]), (0x200000000880000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1509, 1511, 1515, 1517, 1518]), (0x200000000041200200000200000000200000009000000000000000000000000000000000000000000, [1505, 1507, 1508, 1509, 1515, 1518, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1510, 1513, 1514, 1515, 1517, 1523]), (0x50000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1510, 1515, 1518, 1522, 1523]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1508, 1511, 1514, 1515, 1517, 1518]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1510, 1512, 1513, 1515, 1522, 1523, 1527]), (0x2000000000000008000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1510, 1515, 1517, 1518, 1525]), (0x2000020000000000808020020808000928200000008020000000000000000000000000000000000000000000000, [1505, 1507, 1513, 1515, 1516, 1518, 1523, 1526]), (0x200000000000000000000000000000000000000800000000000000000000000000000000000000000000000, [1505, 1507, 1513, 1515, 1517, 1518, 1523, 1526]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1514, 1515, 1518, 1520, 1522, 1523]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1507, 1515, 1518, 1520, 1523, 1527, 1528]), (0x4000000000000000000000000000000000000000000000, [1505, 1508, 1509, 1511, 1518, 1519, 1521, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1509, 1514, 1515, 1516, 1518, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1515, 1516, 1518, 1519]), (0x4000000000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1516, 1518, 1519, 1521]), (0x800000020424000180521020004020128100400100000000000000000000000000000000000000000000, [1505, 1508, 1511, 1512, 1516, 1519, 1522, 1524]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1514, 1516, 1518, 1524, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1514, 1516, 1519, 1522, 1524]), (0x100000000000000000000804000001000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1515, 1516, 1517, 1519, 1524]), (0x40000000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1512, 1516, 1517, 1519, 1522, 1524]), (0x400000000000000000000000000000000000000000000000000000000000000, [1505, 1508, 1513, 1515, 1516, 1519, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1510, 1511, 1517, 1520, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1512, 1517, 1518, 1520, 1522, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000, [1505, 1509, 1514, 1515, 1516, 1517, 1519, 1520]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1505, 1512, 1513, 1516, 1519, 1520, 1521, 1522, 1523]), (0x80800002020000000000008000000000000000000000000000000000000000000000800000000000000000000000002000000000000000000000000020010000000000000000000000000000000000, [1506, 1507, 1508, 1509, 1514, 1517, 1521, 1522]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1508, 1509, 1517, 1520, 1521, 1522]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1508, 1510, 1514, 1517, 1519, 1521, 1522]), (0x80000000000000000000000000000000000000000, [1506, 1507, 1508, 1514, 1515, 1516, 1517, 1519]), (0x1000000010400080000000000000000000000000000000000000, [1506, 1507, 1508, 1514, 1518, 1522, 1524, 1527]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1513, 1514, 1517, 1518, 1521, 1522]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1515, 1517, 1518, 1522, 1525]), (0x2000000000000080000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1519, 1521, 1522]), (0x8000000000000000000008000000000000000000000000000000000000000000000000080000000000000400000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1522, 1524, 1525]), (0x10000000000000000000000400000000000020000200010002400000000000000000000000000000000000c0000000200002000000080000000000000000000000000000000000, [1506, 1507, 1509, 1514, 1517, 1522, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1509, 1518, 1519, 1521, 1522, 1523]), (0x4000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000, [1506, 1507, 1510, 1514, 1517, 1522, 1525, 1527]), (0x8000200000000000000000000000000000000000000000000080000000000000002000000000000010000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1512, 1514, 1522, 1524, 1525]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1507, 1514, 1515, 1518, 1522, 1524, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1510, 1514, 1515, 1517, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1514, 1516, 1518, 1519, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1515, 1517, 1520, 1523, 1525]), (0x4080100000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000, [1506, 1508, 1509, 1518, 1519, 1521, 1522, 1523]), (0x100000100000000000000000000000000000000000008000000000000000000000000000400000000000000000000000000000000, [1506, 1508, 1510, 1514, 1517, 1522, 1525, 1527]), (0x4000000000000100000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1510, 1518, 1519, 1521, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1511, 1513, 1514, 1521, 1522, 1524, 1526]), (0x100000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000, [1506, 1508, 1511, 1514, 1518, 1519, 1521, 1522]), (0x800000000000000100000000000000000000000000000000000000, [1506, 1508, 1512, 1513, 1514, 1516, 1517, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000001004000000000004400000000002000000000000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1519, 1522, 1527]), (0x8001000000000200000000000000000000000000000002000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1520, 1522, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1512, 1514, 1517, 1521, 1522, 1525]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1515, 1517, 1519, 1522, 1527]), (0x10000400000000000000000000000000000000000, [1506, 1508, 1514, 1516, 1518, 1522, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1516, 1520, 1522, 1525, 1527]), (0x40000000000000000010080000010000000000010000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1517, 1519, 1522, 1525, 1527]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1508, 1514, 1517, 1521, 1522, 1525, 1527]), (0x4000000000000000000000000000000000000100000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1510, 1514, 1517, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1511, 1512, 1514, 1516, 1519, 1521, 1522]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1512, 1513, 1519, 1520, 1521, 1522]), (0x10000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1513, 1518, 1519, 1521, 1522, 1523]), (0x1001000000000000000000000000000000000000000000000000000400000000000000000000000000, [1506, 1509, 1514, 1515, 1517, 1519, 1522, 1527]), (0x100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1514, 1516, 1517, 1522, 1524, 1525]), (0x10081000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1509, 1514, 1516, 1517, 1524, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1511, 1513, 1521, 1522, 1523, 1524]), (0x40000000000010000000001000000100000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1511, 1514, 1517, 1522, 1525, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1512, 1514, 1517, 1522, 1525, 1527]), (0x4000000000000000000000000000000000000000000, [1506, 1510, 1513, 1515, 1518, 1520, 1521, 1522, 1523]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1513, 1518, 1519, 1521, 1522, 1523]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1510, 1514, 1515, 1517, 1519, 1522, 1527]), (0x2000000000000000000000000000, [1506, 1511, 1512, 1513, 1514, 1516, 1518, 1524, 1525]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1512, 1513, 1514, 1516, 1518, 1525]), (0x400000000102000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1512, 1514, 1517, 1519, 1521, 1522, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1513, 1514, 1519, 1522, 1524, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1513, 1518, 1519, 1521, 1522, 1523]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1515, 1517, 1519, 1521, 1522, 1526]), (0x100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1516, 1519, 1521, 1522, 1524]), (0x10800800000000002000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1516, 1521, 1522, 1524, 1526]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1518, 1521, 1522, 1525]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1518, 1521, 1522, 1526, 1528]), (0x400000000000000000000400010080010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1519, 1522, 1525, 1527]), (0x10000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1519, 1522, 1526, 1527]), (0x2000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1511, 1514, 1517, 1520, 1522, 1525, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1516, 1517, 1518, 1525]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1517, 1519, 1521, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1513, 1514, 1521, 1522, 1524, 1525]), (0xa102182000000860020832908a008aa2288a2028001a5831000e008000880a0000001080000000000000000000000000000000000000000000000020010000000080000000000000000000000000000, [1506, 1512, 1514, 1515, 1517, 1519, 1522, 1525]), (0x8000400000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1516, 1517, 1519, 1522, 1525]), (0x1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000, [1506, 1512, 1514, 1516, 1518, 1522, 1525, 1527]), (0x2000000000010002000002080000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1516, 1522, 1524, 1525]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1518, 1520, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1518, 1521, 1522, 1525]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1519, 1520, 1522, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1512, 1514, 1517, 1520, 1522, 1523, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1513, 1514, 1515, 1517, 1520, 1522, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1506, 1514, 1515, 1517, 1519, 1522, 1525, 1527]), (0x8000000000000000000080000000000000000000000000, [1507, 1508, 1509, 1510, 1515, 1517, 1519, 1523]), (0x20000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000240000000000002008000042069000240200002, [1507, 1508, 1509, 1510, 1515, 1518, 1522, 1523]), (0x1000000000000080000000000400000000000, [1507, 1508, 1509, 1515, 1518, 1520, 1522, 1523]), (0x40000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1515, 1519, 1521, 1522, 1523]), (0x8000000000000000000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1509, 1515, 1519, 1523, 1525, 1528]), (0x100000000000000000, [1507, 1508, 1510, 1512, 1514, 1522, 1523, 1524, 1527]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000, [1507, 1508, 1510, 1515, 1516, 1517, 1518, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000008100101000000200, [1507, 1508, 1510, 1515, 1518, 1520, 1522, 1523]), (0x40000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1518, 1523, 1525, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1518, 1523, 1526, 1528]), (0x1000000000000000000000000000000000000000, [1507, 1508, 1510, 1515, 1521, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1510, 1517, 1518, 1521, 1525, 1526]), (0x100000000200000000000000000000000000000000000000000000000200040000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000, [1507, 1508, 1511, 1515, 1517, 1518, 1519, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1511, 1515, 1518, 1523, 1526, 1528]), (0x800000000000, [1507, 1508, 1512, 1515, 1518, 1520, 1522, 1523]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1515, 1516, 1519, 1520, 1523, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1513, 1515, 1517, 1518, 1519, 1526]), (0x800000000000000000000000, [1507, 1508, 1513, 1515, 1518, 1523, 1525, 1526]), (0x200000000000000000000000000080, [1507, 1508, 1513, 1515, 1523, 1525, 1526]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1508, 1515, 1516, 1519, 1523, 1525, 1528]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000, [1507, 1508, 1517, 1518, 1520, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1513, 1517, 1518, 1520, 1521]), (0x10000000000000000000000000000000, [1507, 1509, 1510, 1514, 1515, 1517, 1519, 1526]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1510, 1515, 1516, 1517, 1518, 1523, 1526]), (0x200000000000000208000000000000000000000000000200000000000000008000000040000200000004200000000000000, [1507, 1509, 1510, 1519, 1520, 1522, 1523, 1524]), (0x1000000000000000, [1507, 1509, 1511, 1515, 1516, 1518, 1520, 1522, 1523]), (0x8000080000000000000000000200000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1511, 1515, 1517, 1518, 1519, 1526]), (0x2000000000040000000000000000000000000000000000000000000, [1507, 1509, 1511, 1519, 1520, 1522, 1523, 1524]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1512, 1513, 1514, 1515, 1520, 1523, 1528]), (0x1001000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000, [1507, 1509, 1513, 1515, 1518, 1520, 1522, 1523]), (0x200000000000000000000008000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1513, 1515, 1518, 1520, 1523, 1528]), (0x8000200000000000000000000, [1507, 1509, 1513, 1515, 1518, 1521, 1523, 1526]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1516, 1518, 1520, 1523, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1517, 1519, 1523, 1526, 1528]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1518, 1520, 1523, 1526, 1528]), (0x40000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1515, 1518, 1520, 1523, 1527, 1528]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1509, 1516, 1517, 1518, 1519, 1520, 1528]), (0x200000000000000008, [1507, 1510, 1511, 1515, 1516, 1518, 1520, 1523]), (0x1000000000000000000, [1507, 1510, 1512, 1515, 1518, 1519, 1522, 1523, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1514, 1515, 1517, 1518, 1519, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000, [1507, 1510, 1514, 1515, 1517, 1518, 1522, 1525]), (0x4000000000000000000, [1507, 1510, 1514, 1519, 1520, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1510, 1515, 1517, 1518, 1523, 1525, 1526]), (0x20000000000000000000000000000, [1507, 1511, 1512, 1515, 1517, 1523, 1525, 1526]), (0x10000000000000000, [1507, 1511, 1514, 1515, 1517, 1518, 1521, 1522, 1525]), (0x400000000000000000000, [1507, 1512, 1513, 1514, 1515, 1517, 1518, 1520, 1522]), (0x80000000000000000000, [1507, 1512, 1513, 1514, 1515, 1517, 1519, 1520]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1514, 1515, 1517, 1518, 1522, 1525]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1517, 1519, 1521, 1522, 1523, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1512, 1515, 1518, 1520, 1523, 1527, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1514, 1515, 1518, 1520, 1522, 1523]), (0x1080000200000800200001000200808200400080800000000000000000000000000000000000000000000000001000000000000000200000002a2f2c8008200020000020882228000008410, [1507, 1513, 1515, 1516, 1518, 1520, 1523, 1526]), (0x800000000000000000000000000000, [1507, 1513, 1515, 1517, 1518, 1520, 1523, 1526]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1513, 1515, 1517, 1523, 1525, 1526]), (0x800000, [1507, 1513, 1515, 1518, 1519, 1521, 1523, 1526]), (0x40000040000000040002080000, [1507, 1513, 1515, 1518, 1520, 1522, 1523, 1527]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1516, 1518, 1520, 1523, 1528]), (0x100000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1507, 1514, 1515, 1516, 1518, 1521, 1523, 1528]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1511, 1516, 1517, 1519, 1524, 1527]), (0x2000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1511, 1516, 1518, 1520, 1524]), (0x4000020000000000000000000000000000000020000000000000020000000000020000000000000000000000000000000000000000000000000204800000000000000000800000000000000000000, [1508, 1509, 1510, 1511, 1516, 1519, 1523, 1524]), (0x800000000000000000, [1508, 1509, 1510, 1513, 1514, 1516, 1518, 1521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1513, 1519, 1521, 1523, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1516, 1519, 1521, 1523, 1524]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1510, 1516, 1520, 1522, 1523, 1524]), (0x4000040000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1513, 1516, 1518, 1519, 1521]), (0x800000000000000000000000000000000, [1508, 1509, 1511, 1514, 1516, 1518, 1520, 1522, 1524]), (0x10000, [1508, 1509, 1511, 1515, 1516, 1519, 1520, 1523, 1524]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1515, 1517, 1519, 1521, 1522]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1509, 1511, 1516, 1519, 1520, 1522, 1524]), (0x20000000000000000800000000, [1508, 1509, 1511, 1516, 1519, 1521, 1523, 1524]), (0x1000000000000000000000000000000, [1508, 1509, 1511, 1516, 1519, 1524, 1526, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000040, [1508, 1509, 1512, 1516, 1518, 1519, 1520, 1527]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000, [1508, 1509, 1513, 1516, 1519, 1521, 1523, 1524]), (0x100000000000000000000000000000000000, [1508, 1510, 1511, 1517, 1518, 1521, 1523, 1524, 1525]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1511, 1518, 1519, 1521, 1524, 1525, 1526]), (0x20000000000000000020, [1508, 1510, 1512, 1516, 1518, 1519, 1520, 1527]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1512, 1520, 1521, 1523, 1524, 1525]), (0x4000000, [1508, 1510, 1513, 1516, 1520, 1521, 1523, 1524]), (0x20500000000800800000000000000000000000000000000004000000000000000000000000000001000000000000000000000000000000000000000000000004004000000000000000000100000, [1508, 1510, 1514, 1516, 1519, 1521, 1523, 1524]), (0x800000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1510, 1515, 1520, 1521, 1523, 1524, 1525]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1513, 1519, 1520, 1521, 1523, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000, [1508, 1511, 1515, 1516, 1518, 1519, 1523, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1511, 1515, 1520, 1521, 1523, 1524, 1525]), (0x800, [1508, 1514, 1515, 1516, 1518, 1519, 1520, 1527]), (0x4000000000100000000000000000000000000, [1508, 1514, 1515, 1516, 1519, 1521, 1523, 1524]), (0x40000, [1508, 1514, 1515, 1516, 1520, 1523, 1524, 1527]), (0x4000000000000000000000000000000000000000040040000000001000001000000000000000400000004000000000000000000400000000241000001040000000000041a8020000, [1508, 1514, 1516, 1517, 1519, 1521, 1524, 1527]), (0x800000000000000000000000000000000000000000, [1508, 1514, 1516, 1518, 1519, 1521, 1524, 1527]), (0x20000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1508, 1514, 1516, 1519, 1521, 1523, 1524, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1514, 1516, 1518, 1522, 1527]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1511, 1512, 1517, 1519, 1521, 1525]), (0x40001000000000000400401000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010052002000000002000002000, [1509, 1510, 1511, 1512, 1517, 1520, 1524, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000, [1509, 1510, 1511, 1517, 1518, 1519, 1520, 1522]), (0x80000000000000000, [1509, 1510, 1512, 1514, 1517, 1519, 1520, 1522]), (0x10000000000000000000, [1509, 1510, 1512, 1516, 1517, 1520, 1522, 1523]), (0x1000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1512, 1517, 1520, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1510, 1513, 1517, 1519, 1520, 1521, 1528]), (0x10000000, [1509, 1510, 1514, 1517, 1520, 1522, 1524, 1525]), (0x10000000000, [1509, 1511, 1512, 1515, 1519, 1520, 1522, 1523]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1515, 1517, 1519, 1521, 1522]), (0x400000000000000000, [1509, 1511, 1514, 1517, 1518, 1519, 1520, 1522]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1511, 1514, 1517, 1521, 1522, 1524, 1525]), (0x50000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000000000000000000000000001400000000000080000000000, [1509, 1511, 1515, 1517, 1520, 1522, 1524, 1525]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1514, 1517, 1521, 1522, 1525, 1527]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1512, 1516, 1521, 1522, 1524, 1525, 1526]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1516, 1517, 1520, 1522, 1524, 1525]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1516, 1517, 1521, 1524, 1525, 1528]), (0x400010040000400000000012000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1517, 1518, 1520, 1522, 1525, 1528]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1509, 1515, 1517, 1519, 1525, 1527, 1528]), (0x1, [1510, 1511, 1512, 1513, 1519, 1522, 1526, 1527]), (0x4, [1510, 1511, 1513, 1514, 1516, 1519, 1523, 1526, 1527]), (0x1000000000000000000000, [1510, 1511, 1514, 1516, 1519, 1523, 1524, 1527]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1513, 1514, 1516, 1517, 1519, 1521, 1527]), (0x100, [1510, 1512, 1514, 1518, 1519, 1520, 1521, 1523]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1510, 1512, 1515, 1518, 1519, 1520, 1521, 1523]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1512, 1513, 1514, 1515, 1518, 1519, 1521, 1522, 1526]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000004000, [1511, 1512, 1513, 1519, 1520, 1521, 1522, 1524]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1513, 1514, 1515, 1517, 1519, 1520, 1521, 1522]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1511, 1516, 1517, 1518, 1519, 1520, 1524, 1527]), (0x10000000400000, [1511, 1517, 1519, 1522, 1524, 1525, 1527]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000, [1513, 1517, 1518, 1519, 1522, 1525, 1527])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs32 :
    Inputs 5443200000 840 193 1080000 813349 0 1 need32 base32 gridL32 gridH32 panels32 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows32 : panels32.ok gridL32.out gridH32.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected32 : Needed14_32 :=
  bands doneL32 doneH32 inputs32 rows32
    (xs := needed14_32) (by decide +kernel)

end SunCheck14
end

-- LocalK14R033
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need33 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 6400, 1, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base33 : Fin 14 → ℕ := ![143, 29700, 17820, 1, 1, 3780, 6400, 1, 540, 1, 1, 89100, 41580, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels33 : Panels := ⟨1, 540, 812700, [], addDigits 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9148 0x0, [(0xffffffffffffffffb4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ffffffffffffffffffa00000000, [1505, 1506, 1507, 1508, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522]), (0x4b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0000000000000000005ffffffff, [1506, 1507, 1508, 1509, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs33 :
    Inputs 5443200000 840 394 1080000 2609913 0 1 need33 base33 gridL33 gridH33 panels33 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows33 : panels33.ok gridL33.out gridH33.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected33 : Needed14_33 :=
  bands doneL33 doneH33 inputs33 rows33
    (xs := needed14_33) (by decide +kernel)

end SunCheck14
end

-- LocalK14R034
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need34 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 6400, 7, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base34 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 540, 6400, 3780, 540, 1, 1, 89100, 5940, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels34 : Panels := ⟨1, 540, 923940, [], subDigits 0x4 19824 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10cd3fffffffdfffffffcf30800000000000000000000000000000000000000000000000000000000000000000000, [1711, 1712, 1717, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1733, 1734, 1735]), (0xfffffffffdffffffffff7fffdd7dffffffffffffffef30c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1717, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1727, 1729, 1730, 1731, 1733, 1734, 1735]), (0x200000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1718, 1719, 1720, 1721, 1723, 1724, 1725, 1726, 1728, 1730, 1731, 1733, 1734, 1735, 1736]), (0x200000000000000220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1711, 1718, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1733, 1734, 1735]), (0x30cf7fffffffffffdffff7ff7d77ef7df7fffd03fffffffffffffffe03802000000000000, [1712, 1717, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735]), (0x8000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1717, 1718, 1720, 1721, 1722, 1723, 1724, 1725, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735]), (0x80082881082080002fc0000000000000001fc7fdffffffdfffff, [1718, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1728, 1730, 1731, 1732, 1733, 1734, 1735, 1736]), (0x200000000000000000000000000000000000000000000000000200000, [1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs34 :
    Inputs 5443200000 840 154 1080000 1190485 0 1 need34 base34 gridL34 gridH34 panels34 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows34 : panels34.ok gridL34.out gridH34.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected34 : Needed14_34 :=
  bands doneL34 doneH34 inputs34 rows34
    (xs := needed14_34) (by decide +kernel)

end SunCheck14
end

-- LocalK14R036
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need36 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 1, 6400, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base36 : Fin 14 → ℕ := ![143, 5940, 89100, 1, 3780, 540, 1, 6400, 540, 1, 1, 6237, 29700, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels36 : Panels := ⟨1, 540, 859140, [], subDigits 0x1 19924 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000008200000208000008000000000200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609]), (0xfffff7fffff7dfffffdf7fffff7fffffffffdfffffdffec80c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610]), (0x8000000000000202000000000000000000080000000000000000000000000000000000200000, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609]), (0x137f37ffffffff7ffffffffffffdfdfffffffffffffffffff7ffffffffffffffff6db6db6db6db6db6db4db6db, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1611]), (0x924924924924924924924924, [1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1611, 1614])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs36 :
    Inputs 5443200000 840 73 1080000 1679975 0 1 need36 base36 gridL36 gridH36 panels36 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows36 : panels36.ok gridL36.out gridH36.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected36 : Needed14_36 :=
  bands doneL36 doneH36 inputs36 rows36
    (xs := needed14_36) (by decide +kernel)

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
theorem item15_0 : Run 14 5443200000 (5443200000/6) 92616061 100980121 :=
  selected15 (needed14_15[0]) (List.getElem_mem _)
theorem item16_0 : Run 14 5443200000 (5443200000/6) 162991757 169123457 :=
  selected16 (needed14_16[0]) (List.getElem_mem _)
theorem item17_0 : Run 14 5443200000 (5443200000/6) 276153078 282485658 :=
  selected17 (needed14_17[0]) (List.getElem_mem _)
theorem item19_0 : Run 14 5443200000 (5443200000/6) 84762334 94752874 :=
  selected19 (needed14_19[0]) (List.getElem_mem _)
theorem item20_0 : Run 14 5443200000 (5443200000/6) 268926502 276800782 :=
  selected20 (needed14_20[0]) (List.getElem_mem _)
theorem item21_0 : Run 14 5443200000 (5443200000/6) 216315541 221672981 :=
  selected21 (needed14_21[0]) (List.getElem_mem _)
theorem item22_0 : Run 14 5443200000 (5443200000/6) 345885096 351241896 :=
  selected22 (needed14_22[0]) (List.getElem_mem _)
theorem item23_0 : Run 14 5443200000 (5443200000/6) 446189591 450687791 :=
  selected23 (needed14_23[0]) (List.getElem_mem _)
theorem item24_0 : Run 14 5443200000 (5443200000/6) 35292397 45576697 :=
  selected24 (needed14_24[0]) (List.getElem_mem _)
theorem item25_0 : Run 14 5443200000 (5443200000/6) 314723449 322217569 :=
  selected25 (needed14_25[0]) (List.getElem_mem _)
theorem item26_0 : Run 14 5443200000 (5443200000/6) 185560951 192425971 :=
  selected26 (needed14_26[0]) (List.getElem_mem _)
theorem item27_0 : Run 14 5443200000 (5443200000/6) 64908145 72489745 :=
  selected27 (needed14_27[0]) (List.getElem_mem _)
theorem item28_0 : Run 14 5443200000 (5443200000/6) 55205129 64847369 :=
  selected28 (needed14_28[0]) (List.getElem_mem _)
theorem item29_0 : Run 14 5443200000 (5443200000/6) 367177731 374507151 :=
  selected29 (needed14_29[0]) (List.getElem_mem _)
theorem item30_0 : Run 14 5443200000 (5443200000/6) 194934878 203386078 :=
  selected30 (needed14_30[0]) (List.getElem_mem _)
theorem item31_0 : Run 14 5443200000 (5443200000/6) 417391225 427985485 :=
  selected31 (needed14_31[0]) (List.getElem_mem _)
theorem item32_0 : Run 14 5443200000 (5443200000/6) 211469669 219856869 :=
  selected32 (needed14_32[0]) (List.getElem_mem _)
theorem item33_0 : Run 14 5443200000 (5443200000/6) 433070913 437167893 :=
  selected33 (needed14_33[0]) (List.getElem_mem _)
theorem item34_0 : Run 14 5443200000 (5443200000/6) 168714145 178216525 :=
  selected34 (needed14_34[0]) (List.getElem_mem _)
theorem item36_0 : Run 14 5443200000 (5443200000/6) 81669635 91278935 :=
  selected36 (needed14_36[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  exact ⟨⟨⟨⟨orient (d := 6) item15_0 (by decide),orient (d := 6) item16_0 (by decide)⟩,⟨orient (d := 6) item17_0 (by decide),⟨orient (d := 6) item19_0 (by decide),orient (d := 6) item20_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item21_0 (by decide),orient (d := 6) item22_0 (by decide)⟩,⟨orient (d := 6) item23_0 (by decide),⟨orient (d := 6) item24_0 (by decide),orient (d := 6) item25_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item26_0 (by decide),orient (d := 6) item27_0 (by decide)⟩,⟨orient (d := 6) item28_0 (by decide),⟨orient (d := 6) item29_0 (by decide),orient (d := 6) item30_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item31_0 (by decide),orient (d := 6) item32_0 (by decide)⟩,⟨orient (d := 6) item33_0 (by decide),⟨orient (d := 6) item34_0 (by decide),orient (d := 6) item36_0 (by decide)⟩⟩⟩⟩⟩
