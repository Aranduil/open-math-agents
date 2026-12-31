import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H3_R1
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

def needed14_108 : List (ℕ × ℕ) := [(882863,9837683)]

def Needed14_108 : Prop := Band 14 5443200000 840 97 1620000 needed14_108

def needed14_110 : List (ℕ × ℕ) := [(3974286,15378222)]

def Needed14_110 : Prop := Band 14 5443200000 840 172 1620000 needed14_110

def needed14_111 : List (ℕ × ℕ) := [(3223261,14416381)]

def Needed14_111 : Prop := Band 14 5443200000 840 76 1620000 needed14_111

def needed14_112 : List (ℕ × ℕ) := [(2996071,15714151)]

def Needed14_112 : Prop := Band 14 5443200000 840 196 1620000 needed14_112

def needed14_113 : List (ℕ × ℕ) := [(2722963,15757267)]

def Needed14_113 : Prop := Band 14 5443200000 840 316 1620000 needed14_113

def needed14_114 : List (ℕ × ℕ) := [(6356368,16625872)]

def Needed14_114 : Prop := Band 14 5443200000 840 7 1620000 needed14_114

def needed14_115 : List (ℕ × ℕ) := [(7677913,19143193)]

def Needed14_115 : Prop := Band 14 5443200000 840 31 1620000 needed14_115

def needed14_116 : List (ℕ × ℕ) := [(6361582,19649902)]

def Needed14_116 : Prop := Band 14 5443200000 840 49 1620000 needed14_116

def needed14_117 : List (ℕ × ℕ) := [(10443828,17507703)]

def Needed14_117 : Prop := Band 14 5443200000 840 394 1620000 needed14_117

def needed14_118 : List (ℕ × ℕ) := [(7868273,18654833), (7044593,7867313)]

def Needed14_118 : Prop := Band 14 5443200000 840 154 1620000 needed14_118

def needed14_119 : List (ℕ × ℕ) := [(7193185,19152865)]

def Needed14_119 : Prop := Band 14 5443200000 840 73 1620000 needed14_119

def needed14_120 : List (ℕ × ℕ) := [(4806299,15632219)]

def Needed14_120 : Prop := Band 14 5443200000 840 321 1620000 needed14_120

def needed14_121 : List (ℕ × ℕ) := [(5450136,17054520)]

def Needed14_121 : Prop := Band 14 5443200000 840 266 1620000 needed14_121

def needed14_122 : List (ℕ × ℕ) := [(3466228,18707188)]

def Needed14_122 : Prop := Band 14 5443200000 840 271 1620000 needed14_122

def needed14_123 : List (ℕ × ℕ) := [(7733599,18409399)]

def Needed14_123 : Prop := Band 14 5443200000 840 146 1620000 needed14_123

def needed14_125 : List (ℕ × ℕ) := [(10092651,11029611), (11142507,11552619)]

def Needed14_125 : Prop := Band 14 5443200000 840 306 1620000 needed14_125

def needed14_126 : List (ℕ × ℕ) := [(9496168,16268200)]

def Needed14_126 : Prop := Band 14 5443200000 840 402 1620000 needed14_126

def needed14_127 : List (ℕ × ℕ) := [(10082484,18318564)]

def Needed14_127 : Prop := Band 14 5443200000 840 41 1620000 needed14_127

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
def gridL119 : Grid := ⟨10, 1581, 0, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 26, 31, 34, 35, 41, 44, 47, 55, 62, 71, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 143, 161, 167, 188, 191, 215, 223, 242, 251, 255, 287, 314, 335, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 539, 559, 566, 629, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343, 1439, 1511, 1535]), [(0, (.dup 286 (.both (.dup 572 (.dup 143 .one)) (.add 1287 .one)))), (10, (.both (.both (.both (.dup 5 (.both (.dup 1 (.dup 2 .one)) (.add 134 .one))) (.add 4 (.both (.dup 10 (.add 35 (.both (.dup 110 .one) (.add 230 .one)))) (.both (.dup 7 .one) (.add 123 (.both (.dup 32 (.add 96 .one)) (.dup 47 .one))))))) (.add 399 (.both (.dup 48 .one) (.add 112 .one)))) (.add 639 (.both (.both (.dup 60 .one) (.add 160 (.both (.dup 96 .one) (.add 208 .one)))) (.add 480 (.both (.dup 14 .one) (.add 95 (.both (.dup 16 (.add 65 .one)) (.dup 185 .one))))))))), (6, (.both (.both (.both (.dup 6 (.both (.dup 1 (.dup 2 .one)) (.add 5 (.both (.dup 9 (.dup 69 .one)) (.add 24 (.both (.dup 4 (.add 20 .one)) (.both (.dup 12 .one) (.add 34 (.dup 98 .one))))))))) (.add 4 (.both (.dup 80 (.add 11 (.both (.dup 7 (.add 9 .one)) (.both (.dup 30 (.add 224 .one)) (.both (.dup 64 .one) (.add 184 .one)))))) (.both (.dup 9 (.both (.dup 13 .one) (.add 58 .one))) (.add 30 (.both (.dup 10 (.dup 105 .one)) (.add 65 (.both (.dup 27 (.add 8 (.dup 297 .one))) (.both (.dup 24 (.add 236 .one)) (.both (.dup 64 (.add 284 .one)) (.both (.dup 89 .one) (.add 188 .one)))))))))))) (.add 524 (.both (.dup 10 (.add 105 .one)) (.both (.dup 35 .one) (.add 147 .one))))) (.add 755 (.both (.dup 352 (.add 12 (.dup 32 .one))) (.both (.dup 80 (.add 444 .one)) (.dup 294 .one)))))), (3, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.dup 30 .one))))) (.add 7 (.both (.dup 2 (.add 6 .one)) (.dup 12 .one)))) (.add 35 (.both (.dup 6 (.both (.dup 2 (.add 12 .one)) (.both (.dup 9 (.add 39 .one)) (.dup 28 .one)))) (.add 4 (.both (.dup 32 (.both (.dup 16 (.add 40 .one)) .one)) (.add 5 (.both (.dup 15 (.dup 60 .one)) (.add 18 (.dup 37 .one))))))))) (.add 134 (.both (.both (.dup 48 (.add 27 (.both (.dup 6 .one) (.add 30 (.both (.dup 16 (.add 192 .one)) (.both (.dup 36 (.add 60 .one)) (.dup 320 .one))))))) (.both (.dup 45 (.both (.dup 90 (.dup 180 .one)) (.add 345 .one))) (.add 5 (.both (.dup 54 (.add 49 (.dup 135 .one))) (.both (.dup 9 (.add 427 .one)) (.both (.dup 10 .one) (.add 35 (.both (.dup 24 (.add 81 .one)) (.both (.dup 25 .one) (.add 145 (.both (.dup 30 .one) (.add 100 .one)))))))))))) (.add 505 (.both (.dup 12 (.add 116 .one)) (.both (.dup 35 .one) (.add 80 (.both (.dup 40 (.add 80 .one)) (.dup 176 .one))))))))))], subDigits 0xdb6cb0cb6db6c880000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000bffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff400107100000137ffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffffbffef8efffffec80000000000000010000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff249248249249240000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107100000137ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64934f349249377ffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffff400000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 4800 0xfffef8efffffec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c90000009b6db7db6db6dbfffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000107100000137ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000937000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL118 : Grid := ⟨9, 1269, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 20, 24, 31, 34, 35, 44, 49, 55, 63, 79, 80, 83, 95, 104, 107, 119, 125, 127, 134, 139, 149, 159, 174, 188, 191, 199, 215, 223, 224, 242, 251, 255, 269, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 647, 671, 674, 699, 719, 755, 767, 799, 863, 895, 959, 971, 1007, 1133, 1151, 1199, 1214, 1259]), [(0, (.dup 1001 .one)), (2, (.dup 891 .one)), (4, (.both (.dup 6 (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.both (.dup 12 .one) (.add 24 (.both (.dup 34 .one) (.add 90 (.dup 42 .one))))))) (.add 479 .one))) (.add 4 (.both (.both (.dup 96 (.add 27 (.both (.dup 192 (.both (.dup 48 (.add 64 .one)) .one)) (.add 128 (.dup 164 .one))))) (.both (.dup 35 (.both (.dup 40 .one) (.add 100 (.dup 175 .one)))) (.add 11 (.both (.dup 21 (.add 19 (.dup 25 .one))) (.both (.dup 162 (.add 11 (.dup 216 .one))) (.both (.dup 27 (.add 92 .one)) (.both (.dup 164 .one) (.add 432 .one)))))))) (.add 507 (.both (.dup 324 (.add 28 (.both (.dup 54 (.add 216 .one)) (.dup 108 .one)))) (.both (.dup 48 (.both (.dup 160 .one) (.add 448 .one))) (.add 55 (.both (.dup 128 (.add 73 (.dup 256 .one))) (.both (.dup 9 .one) (.add 63 (.both (.dup 105 (.add 210 .one)) .one)))))))))))), (9, (.both (.dup 12 (.add 1 (.both (.both (.dup 24 (.add 2 (.both (.dup 2 .one) (.add 20 (.dup 48 .one))))) (.both (.dup 1 (.dup 6 .one)) (.add 126 (.both (.dup 40 .one) (.add 196 (.dup 96 .one)))))) (.add 754 (.dup 204 .one))))) (.both (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 38 (.both (.dup 11 .one) (.add 35 (.dup 55 .one))))))) (.both (.dup 27 (.add 26 (.both (.dup 54 (.add 135 .one)) .one))) (.both (.dup 32 (.add 111 (.dup 80 .one))) (.both (.dup 4 .one) (.add 63 (.both (.dup 16 (.add 176 .one)) (.both (.dup 56 .one) (.add 146 .one)))))))) (.add 279 (.both (.dup 192 (.add 40 (.both (.dup 24 (.add 328 .one)) (.both (.dup 64 .one) (.add 128 .one))))) (.both (.dup 63 (.add 35 (.both (.dup 252 .one) (.add 837 .one)))) (.both (.dup 540 (.add 125 (.both (.dup 135 .one) (.add 315 .one)))) (.both (.dup 14 (.add 840 .one)) (.both (.dup 74 (.add 206 .one)) (.both (.dup 86 (.add 530 .one)) .one)))))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) (.dup 30 .one)))) (.add 44 (.both (.dup 6 (.add 3 (.both (.dup 2 .one) (.add 16 (.both (.dup 9 (.add 11 .one)) (.both (.dup 24 (.add 56 .one)) .one)))))) (.both (.dup 12 (.add 51 (.both (.dup 4 .one) (.add 32 .one)))) (.both (.dup 33 (.add 27 (.dup 63 .one))) (.both (.dup 17 (.add 18 .one)) .one)))))) (.add 174 (.both (.both (.dup 24 (.add 17 (.both (.dup 8 .one) (.add 64 (.both (.dup 36 (.add 44 .one)) .one))))) (.both (.dup 27 (.add 50 (.both (.dup 63 .one) (.add 153 .one)))) (.both (.dup 30 (.add 145 (.dup 130 .one))) (.both (.dup 14 .one) (.add 35 (.both (.dup 16 (.add 222 .one)) (.both (.dup 33 .one) (.add 174 .one)))))))) (.add 311 (.both (.dup 72 (.add 18 (.both (.dup 48 (.add 96 .one)) (.dup 264 .one)))) (.both (.dup 81 (.both (.dup 189 .one) (.add 378 .one))) (.add 26 (.both (.dup 160 (.add 28 (.dup 260 .one))) (.both (.dup 13 .one) (.add 48 (.both (.dup 70 .one) (.add 250 (.both (.dup 76 (.add 86 .one)) (.both (.dup 120 (.add 270 .one)) .one)))))))))))))))], addDigits 0xc73dfffffffffe0c0000ffbfffa3ff7dfffffdf7fffff7fff001000000008000000000000000001200000008000000000000000000000080000000000000000200040008000000000000000000000000008000008200000000000004000200000000001200000040008001000000000001000000000000000000000000000000000000000000000000000000000008000fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001000000008000000200000000001000040008000000200000000001000080000000000000000200000008000000000000000000000040008001008000000000000004000200000000001000000000008001200000000001000000000000000000000000000000000000000000000200000208000008000ffeffffffff7fffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffffffffffdfffffff7ffffffffffffffffffffffffffffffff7dfffffffffffffffffdffffffffffedffffffbfff7ffeffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbffffffffffdffffffffffeffff7ffffffffffffffffdfffbfff7ffffffffffffffffffffffbfff7ffeff7dfffffffffffffbfffdffffffffffedffffffffff7ffedffffffffffefffffffffffffffdffffffbfffffffffffffffffffffffffffffbffffff7fffffeffffffff7fffffffffffffffffedfffbfff7fffffedffffffffffefffffffffffffffffeffffffffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffffffffffffffffffffbfffffffdffffffffffffffffffffffffffdffffffbfffffffffffffffffffffffffffffbffffffffffffefbffffff7fffffffffffffffffeffffffff6fffffefffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffffffffff7fffdf7ffffffffffffffffffffffffffffffffefffffffffffeffffffff7ffffffffffffdffff3ac20000400001f3ffff0040005c008200000248000008000ffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffefffffffffffffffdffffffffffffffffffffffffffffffffffffbffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0010400000080000000000000000012c07ddfffffffffffffffffffffffff7ffffffffffffffffdfffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffffffefffffffffff7ffffffffffffffeffffffffffffff3ac20000400001f3ffff0040005c00800000004000000000000000000000000000000000000000000000000000000000000000000000008000000000000000020004000800000000000000000000000000000000820000000000000400020000000000120000004000800100000000000100000000000000020000004000000000000000000000000000004000000800000104000000800000020000000000120004000900000120000000000100000000000000000100000000000000000000000100000000004000800120800000000000000000000000000000000100004000000120000000800000000000020000c73dfffffffffe0c0000ffbfffa3ff7dfffffdf7fffff7ffffffffffffffffffffffffffffffffff3f822 816 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL116 : Grid := ⟨10, 1501, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 431, 447, 479, 485, 503, 511, 524, 539, 559, 575, 599, 629, 639, 647, 755, 799, 863, 895, 899, 959, 1049, 1079, 1199]), [(0, (.dup 1001 .one)), (1, (.both (.dup 550 (.dup 275 .one)) (.add 1375 .one))), (10, (.both (.both (.dup 6 (.both (.dup 1 .one) (.add 2 (.both (.dup 3 .one) (.add 12 (.both (.dup 22 (.add 27 .one)) .one)))))) (.add 3 (.both (.dup 1 (.both (.dup 23 .one) (.add 76 .one))) (.add 21 (.both (.dup 63 (.add 80 (.both (.dup 7 .one) (.add 210 .one)))) (.both (.dup 5 (.dup 10 .one)) (.add 103 (.both (.dup 29 (.add 32 .one)) (.both (.dup 50 (.add 222 .one)) .one))))))))) (.add 566 (.both (.dup 297 (.both (.dup 27 (.add 81 .one)) .one)) (.add 9 (.both (.dup 96 (.dup 224 .one)) (.add 192 (.both (.dup 48 (.add 384 .one)) (.both (.dup 72 .one) (.add 240 .one)))))))))), (9, (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 9 .one))) (.add 19 (.both (.dup 28 (.add 8 (.dup 52 .one))) (.both (.dup 68 (.add 232 .one)) (.dup 120 .one)))))) (.add 8 (.both (.dup 216 (.add 18 (.both (.dup 48 (.add 45 (.dup 96 .one))) (.both (.dup 37 .one) (.add 135 (.both (.dup 90 (.add 108 .one)) .one)))))) (.both (.dup 7 (.add 26 (.both (.dup 28 .one) (.add 93 (.dup 432 .one))))) (.both (.dup 9 (.add 72 (.both (.dup 15 .one) (.add 99 .one)))) (.both (.dup 28 (.add 411 (.dup 92 .one))) (.both (.dup 5 (.add 31 .one)) (.both (.dup 6 .one) (.add 151 (.both (.dup 16 (.add 64 .one)) (.dup 32 .one))))))))))) (.add 629 (.both (.both (.dup 192 (.add 18 (.both (.dup 24 .one) (.add 120 .one)))) (.both (.dup 10 .one) (.add 90 (.both (.dup 16 (.add 288 .one)) (.both (.dup 27 (.add 225 .one)) (.both (.dup 86 (.add 90 .one)) .one)))))) (.add 450 (.both (.dup 14 (.add 40 .one)) (.dup 72 .one))))))), (4, (.both (.both (.both (.dup 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 13 .one))) (.add 4 .one))) (.add 11 (.dup 6 .one))) (.add 23 (.both (.dup 16 (.both (.dup 10 (.add 30 .one)) (.dup 72 .one))) (.add 3 (.both (.dup 3 (.add 15 (.dup 63 .one))) (.both (.dup 1 (.add 8 .one)) (.both (.dup 47 (.add 54 .one)) .one))))))) (.add 134 (.both (.both (.dup 45 (.both (.dup 9 .one) (.add 108 (.dup 27 .one)))) (.add 5 (.both (.dup 30 (.add 22 (.dup 48 .one))) (.both (.dup 4 (.add 112 .one)) (.both (.dup 56 (.add 84 .one)) .one))))) (.add 185 (.both (.dup 162 (.add 4 (.both (.dup 27 (.add 54 .one)) .one))) (.both (.dup 16 (.dup 112 .one)) (.add 40 (.both (.dup 144 (.dup 216 .one)) (.add 24 (.both (.dup 128 (.add 256 .one)) .one)))))))))))], subDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 10008 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffff79c7c718000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000863838e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL113 : Grid := ⟨13, 1406, 0, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 174, 179, 188, 191, 199, 215, 224, 239, 255, 269, 287, 299, 319, 349, 359, 383, 399, 404, 431, 447, 449, 524, 539, 575, 599, 671, 767, 809, 944, 1295]), [(13, (.dup 1001 .one)), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.both (.dup 105 (.both (.dup 14 (.dup 63 .one)) (.add 28 (.both (.dup 42 (.add 28 (.dup 462 .one))) (.dup 280 .one))))) (.add 7 (.both (.dup 28 (.both (.dup 14 .one) (.add 210 (.dup 126 .one)))) (.add 266 (.both (.dup 56 (.dup 168 .one)) (.add 280 .one)))))) (.add 889 (.both (.both (.dup 49 .one) (.add 112 .one)) (.add 154 (.both (.dup 70 .one) (.add 210 .one))))))), (10, (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 11 .one))) (.add 20 .one))) (.add 8 (.both (.dup 40 (.add 26 (.both (.dup 5 .one) (.add 125 (.dup 160 .one))))) (.both (.dup 39 (.both (.dup 45 (.add 96 .one)) .one)) (.add 6 (.both (.dup 19 (.add 209 .one)) (.both (.dup 55 .one) (.add 300 .one)))))))) (.add 447 (.both (.dup 200 (.both (.dup 40 (.add 152 .one)) (.both (.dup 252 .one) (.add 632 .one)))) (.add 64 (.both (.dup 378 (.add 55 (.both (.dup 42 (.add 63 .one)) (.dup 189 .one)))) (.both (.dup 256 (.both (.dup 32 (.add 352 .one)) .one)) (.add 48 (.both (.dup 12 (.add 400 .one)) (.both (.dup 115 .one) (.add 250 (.dup 405 .one)))))))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) .one))) (.add 41 (.both (.dup 6 (.both (.dup 4 (.add 8 .one)) (.both (.dup 9 (.add 33 .one)) (.dup 22 .one)))) (.add 3 (.both (.dup 4 (.add 51 (.dup 12 .one))) (.both (.dup 8 (.add 27 .one)) (.both (.dup 18 .one) (.add 60 .one)))))))) (.add 119 (.both (.both (.dup 18 (.add 6 (.both (.dup 12 (.add 24 .one)) (.both (.dup 33 (.add 66 .one)) (.dup 144 .one))))) (.both (.dup 8 (.dup 96 .one)) (.add 15 (.both (.dup 25 (.dup 40 .one)) (.add 5 (.both (.dup 49 .one) (.add 160 .one))))))) (.add 195 (.both (.dup 64 (.add 5 (.both (.dup 16 .one) (.add 128 (.dup 128 .one))))) (.both (.dup 45 (.both (.dup 90 .one) (.add 315 .one))) (.add 9 (.both (.dup 26 .one) (.add 96 (.both (.dup 33 (.add 147 .one)) (.both (.dup 39 (.add 66 .one)) (.both (.dup 80 (.add 300 .one)) .one)))))))))))))], subDigits 0x200100000001000000020000000020000000000000000000200000000000000000000000000808000000000000000000000000000000800000000000000000000000000000008000000208100008000000809201820000100008200100800020a20021000008000209028828000060800840000000200008100008001000821009020020200100000008000000020008001800808200000000800000000820000001020008000800ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000020000001000800000000000000100000000008000800000001000000000000800000000000000000000800000000000000000000000000000000000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffff7ffffffdf7effff7ffffff7f6dfe7dffffeffff7dffeff7fffdf5dffdefffff7fffdf6fd77d7ffff9f7ff7bfffffffdffff7effff7ffefff7deff6fdffdfdffefffffff7fffffffdfff7ffe7ff7f7dffffffff7ffffffff7dffffffefdfff7fff7ffffffffffffdffffffefff7ffffffffffffffeffffffffff7fff7fffffffeffffffffffff7ffffffffffffffffffff7ffdffefffffffefffffffdffffffffdffffffffffffeffffffdffffffffff7fffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffefffffffdffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff8 6956 0xffffffffffdffffffefff7ffffffffffffffeffffffffff7fff7fffffffeffffff7fffff7ffffffffffffffffffff7ffdffefffffffefffffffdffffffffdffffffffffffeffffffdffffffffff7fffffffffffffff7f7ffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL112 : Grid := ⟨13, 1406, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 19, 20, 23, 24, 26, 27, 34, 39, 53, 63, 71, 74, 79, 80, 95, 99, 104, 139, 143, 159, 161, 174, 191, 199, 223, 224, 242, 251, 255, 269, 279, 287, 299, 319, 323, 335, 349, 359, 377, 383, 399, 447, 449, 511, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295]), [(0, (.dup 1001 .one)), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (7, (.both (.dup 105 (.both (.both (.dup 14 (.dup 63 .one)) (.add 28 (.both (.dup 28 .one) (.add 70 (.both (.dup 210 .one) (.add 420 .one)))))) (.add 833 .one))) (.add 7 (.both (.dup 28 (.both (.dup 14 .one) (.add 210 (.dup 126 .one)))) (.add 266 (.both (.dup 56 (.both (.dup 168 .one) (.add 420 .one))) (.add 280 (.dup 7 .one)))))))), (6, (.both (.both (.both (.dup 16 (.add 1 (.both (.dup 4 (.add 2 (.both (.dup 1 .one) (.add 8 .one)))) (.both (.dup 26 (.add 12 (.dup 40 .one))) (.both (.dup 24 (.add 198 .one)) (.both (.dup 32 (.add 110 .one)) (.both (.dup 46 .one) (.add 382 (.dup 48 .one))))))))) (.both (.dup 45 (.add 14 (.both (.dup 12 (.dup 48 .one)) (.add 21 (.both (.dup 90 (.add 9 (.dup 180 .one))) (.dup 369 .one)))))) (.both (.dup 4 (.add 2 (.both (.dup 3 .one) (.add 249 (.dup 68 .one))))) (.both (.dup 49 (.both (.dup 14 (.add 125 .one)) .one)) (.add 34 (.both (.dup 62 (.add 65 (.dup 188 .one))) (.both (.dup 70 .one) (.add 157 (.dup 108 .one))))))))) (.add 503 (.both (.dup 21 .one) (.add 72 (.both (.dup 24 .one) (.add 64 .one)))))) (.add 719 (.both (.both (.dup 10 (.add 80 .one)) (.dup 48 .one)) (.add 176 (.both (.dup 4 .one) (.add 64 .one))))))), (10, (.both (.both (.both (.dup 6 (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.dup 12 .one)))) (.add 4 (.dup 11 .one))) (.add 24 (.both (.dup 2 (.both (.dup 3 .one) (.add 15 (.both (.dup 6 (.add 8 .one)) .one)))) (.add 7 (.both (.dup 28 (.both (.dup 1 (.add 3 .one)) .one)) (.add 13 (.dup 25 .one))))))) (.add 71 (.both (.both (.dup 24 (.both (.dup 3 (.add 9 .one)) (.both (.dup 6 (.add 48 .one)) .one))) (.add 3 (.both (.dup 5 (.dup 60 .one)) (.add 15 (.both (.dup 10 .one) (.add 22 (.dup 16 .one))))))) (.add 88 (.both (.dup 27 (.add 2 (.both (.dup 9 (.add 54 .one)) (.dup 126 .one)))) (.both (.dup 80 (.both (.dup 50 (.add 110 .one)) .one)) (.add 8 (.both (.dup 5 (.add 7 .one)) (.both (.dup 32 .one) (.add 192 .one)))))))))))], addDigits 0x200000004100008140000008a04000000000000000208200008000004000040008204824000000040000040000000008804000000200000000000008008840a0c000000208000000008040200000000800000020200a0000880080000002000000c000000800000200800100208800a2c8c8022248828aa0028a24248820a2838802080822084d224a08a2c26c828a08a0c22226ca28008860a24a08024820a20208820a0420020b82c8002ac840a24a08020268a28240009b24e0d22ca2cb08264068324b44209048228224204a2426a22422c820268828320061000328248320020a00a4482000080000420022020000804002080004000020c024808000000800040820000000800000000000000000000000008040820000000000000200000240208024000a08000220220a0000800080800020000000c220020820200200a28108328860a2cac8022268808aa8068a24248820a2c38802880822884d220a08a2c264828208a0c22222ca28008860a24a00020820a20008820a0420020382c8002a8840a24a08020268a28240009b24605220a2c308064068324b44209008228024204a2006222022c02022802832006100422024806002000804000000000000400000800000800000400000000800080000000004000000000000000800400000020000000000000800080020c00000020800000000800000002080880c000800200000000800000040020200204804208004000a00040800220000000108008300020a08a0482000080000420022820000004002c80004000820c824809000040800040820000009804002000200000000000008008040824000009000040208000248fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffbffffff7ffffffffffffffffffff7fffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7fff7ffdfbffffffdf7ffffffff7ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7ffffffffbffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffff7fffffffffffffffff7fffffffffdffffffbffffffffffffdffffffffdfffffffbfffffffbffdffffffffffffffffffffffffffffffffffffbffffffff7fff7fffffffffbfffffffffffffff7ffbffffffdfffffffffffff7fff7ffdfbffffffdf7ffffffff7fffffffdf7f7ffbfff7ffdffffffff7ffffffbffdfdffdfb7fbdf7ffbfff7fffbf7fffdfffffffef7ff7cfffff5ff5fb7dffff7ffffbdffddfdffffffbffdf7fffbffffdf3fdb7f7ffffff7fffbf7dfffffff7fffffffffffffffffffffffff7fbf7dfffffffffffffdfffffdbfdf7fdbfff5fffffddfddf5ffff7fff7f7fffdfffffff3ddffdf7dfdffdff5d7ef7cd779f5d3537fddd977f755ff975dbdb77df5d3c77fdf7f7ddf7b2ddf5f75d3d9b7d7df75f3ddddd35d7ff779f5db5fffdf7df5dfff77df5fbdffdfc7d37ffd577bf5db5f7fdfd975d7dbfff64db9faddf5d3cf7f9bf97cdb4bbdf6ff7dd7fdbdfb5dff9dddfdd3fdfdd7fd7cdff9efffddfdb7fdffdfffffbffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff7ffffffdfffffffffffffffffffffffffbfffffffffffffffffffffddfffffffef7ff7cfffff5ff5fb7dffff7ffffbdffddfdffffffbffdb7fffbfff7df37db7f7ffffbf7fffbf7dffffff77fbffffffdfffffffffffff7ff7fbf7dbffffffffffffdfffffdbfdf64db9faddf5d3cd7d9b597cd3cbb5f6ff7df7fdbdf75dff9d5dfdd3fdf5d7ed7ed779e5d7517d95dd77f7557f975dbdb77df5d3c77fd77f7dd77b2ddf5f75d3d9b7d7df75f3ddddd35d7ff779f5db5fffdf7df5dfff77df5fbdffdfc7d3ffff577bf5db7fffdfd975dfdbfff64fb9fa5d75d3cf7f9bf97cdbcbbdf6ff7df7fdbfffddff9dddfdd3ddfdd7fd7efff9efffcdfdb7edffdffff5bbfffffffffffffffdffdffffffffff3ffffbfff7dfb7dbffeffffbfffffbfffffffff67fbffdfffdfffffffffffff7ff7fbf7fbfffff6ffffbfff7ffffb7008024000a00000200020000000000008000200000000220020020200200228008120060000200000020020000040000000000004 1308 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL115 : Grid := ⟨7, 1360, 0, (10, [0, 1, 2, 4, 5, 6, 17, 27, 223, 255, 349, 383, 539, 566, 674, 699, 799, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (6, (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 30 (.dup 40 .one)) (.add 13 (.dup 6 .one)))))) (.add 7 (.both (.dup 6 (.both (.dup 2 (.add 40 .one)) (.dup 56 .one))) (.add 8 (.both (.dup 4 (.dup 20 .one)) (.add 47 .one)))))) (.add 80 (.both (.both (.dup 15 (.both (.dup 9 .one) (.add 54 (.both (.dup 25 .one) (.add 75 (.dup 90 .one)))))) (.add 19 (.both (.dup 216 (.add 8 (.both (.dup 27 (.add 54 .one)) (.dup 396 .one)))) (.both (.dup 224 (.add 12 (.both (.dup 14 .one) (.add 528 .one)))) (.both (.dup 152 (.dup 348 .one)) (.add 28 (.both (.dup 12 .one) (.add 439 (.both (.dup 44 (.add 189 .one)) (.dup 108 .one)))))))))) (.add 1053 (.dup 66 .one)))))), (7, (.both (.both (.dup 60 (.add 2 (.both (.dup 30 (.add 7 (.both (.dup 5 .one) (.add 20 (.dup 150 .one))))) (.both (.dup 1 (.dup 17 .one)) (.add 9 (.both (.dup 12 .one) (.add 288 (.both (.dup 24 .one) (.add 180 (.dup 160 .one)))))))))) (.both (.dup 27 (.both (.dup 90 (.add 134 (.dup 153 .one))) (.both (.dup 1 (.add 7 .one)) (.both (.dup 4 .one) (.add 26 (.dup 621 .one)))))) (.add 1 (.both (.dup 14 (.both (.dup 40 .one) (.add 110 (.both (.dup 63 .one) (.add 224 .one))))) (.add 4 (.both (.dup 32 (.add 12 (.both (.dup 40 (.add 110 .one)) (.dup 846 .one)))) (.both (.dup 320 (.add 274 (.both (.dup 48 (.add 120 .one)) .one))) (.both (.dup 231 (.add 19 (.dup 500 .one))) (.both (.dup 1 .one) (.add 8 (.dup 306 .one))))))))))) (.add 1049 (.both (.dup 150 .one) (.add 300 .one))))), (3, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.dup 30 .one))))) (.add 7 (.both (.dup 2 (.add 6 .one)) (.dup 12 .one)))) (.add 39 (.both (.dup 6 (.add 2 (.both (.dup 4 (.add 8 .one)) (.both (.dup 11 (.add 22 .one)) (.dup 78 .one))))) (.both (.dup 4 (.add 40 (.both (.dup 12 (.add 16 .one)) .one))) (.both (.dup 23 (.dup 65 .one)) (.add 5 (.dup 27 .one))))))) (.add 134 (.both (.both (.dup 9 (.both (.dup 36 (.add 45 .one)) (.dup 180 .one))) (.add 5 (.both (.dup 32 (.add 20 (.both (.dup 8 .one) (.add 64 (.dup 64 .one))))) (.both (.dup 60 (.add 10 (.dup 90 .one))) (.both (.dup 13 (.add 22 .one)) (.dup 103 .one)))))) (.add 201 (.both (.dup 120 (.add 24 (.both (.dup 15 (.add 45 .one)) (.both (.dup 24 .one) (.add 360 .one))))) (.both (.dup 240 (.both (.dup 64 .one) (.add 224 .one))) (.add 14 (.both (.dup 16 (.add 82 .one)) (.both (.dup 18 (.add 280 .one)) (.both (.dup 28 .one) (.add 217 (.dup 108 .one)))))))))))))], subDigits 0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdffdffdffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffdffffdffffffffff7dffdfff7ffffff7dffdffdffffffffdffdffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffff7fffffffffff8 11948 0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdffdffdffdffffffffffffffffff7fffffffffffffffffffffffffffffffffffffdffffdffffffffffffffffffffffffffffdffffdffffffffff7dffdfff7ffffff7dffdffdffffffffdffdffffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffdfffffffffff7fffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH115 : Grid := ⟨9, 1469, 2, (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), [(5, (.both (.dup 320 .one) (.add 960 .one))), (9, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (0, (.both (.dup 105 (.both (.dup 70 .one) (.add 280 .one))) (.add 35 (.both (.dup 560 (.both (.dup 210 .one) (.add 490 .one))) (.add 1190 .one))))), (4, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.both (.both (.dup 100 (.add 140 .one)) .one) (.add 560 .one))))), (8, (.both (.dup 330 (.add 11 (.both (.both (.dup 110 (.both (.dup 33 .one) (.add 88 .one))) (.add 44 (.both (.dup 132 .one) (.add 264 .one)))) (.add 748 (.both (.dup 55 .one) (.add 220 (.dup 66 .one))))))) (.both (.dup 616 (.add 66 (.both (.dup 44 (.add 187 .one)) (.both (.dup 99 .one) (.add 539 .one))))) (.both (.dup 11 (.add 22 (.dup 55 .one))) (.both (.dup 44 (.add 220 .one)) (.dup 143 .one)))))), (1, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.both (.both (.dup 100 (.add 140 .one)) .one) (.add 560 .one)))))], addDigits 0x80421012220449003b769010b006590ec1578299b1460116c2d21a0441a50437e2d1d1b181296558160dccb0b7e83112d97c64b1af3f3af6c7b875da9765d99527b5a617ea5a58311d0d9fb6ebf43ed9d6aecf6d4dafec9ed792d3077866d6cdfd07ef93d6878bdb79d9fb7cf79676fcbd5fff7ffb31ed1fb675db13d7fbeb3cefeb6da5dbedfb5bfb7e7d77e165aff6d87ffcfbaf7bea8ffbef35f6fffa7bc25befff7f6ebeffdfbfb7dffbabfdfdefef97fdfffef7fefbfd4fbff7befff7fffbfd7fffdfaffffffefffffffffffffff5ffecfffddfffffffbffbfefffffbff7ffbffdfffeffef7ffeffffefffffffffefffdfffffffeeffffffdffff7fffffffffffffffffffffdfdfffdfffffffffeffffffffbfffffffffebfffb7ffffffbfffeedfffff9fffffffffff7fffe7ffffffffbfff7fffffffff7dfbff7fffff7fffffffffffffffffbffffffffffffffffffdfffdffffffffffffffffffffffbffffffffffffffffffffffffffeffffffffffffffbffffffff7fffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffffffffffeefbfffffffffffbfffffffffffffbffbfffffffffffffefffffffffffffffbfbfefffffffffffffffffbfffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffefffffeffffffffffffffffffffeffbffffffffffffffffffffffffffefff7fffbffff7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffdffffffffffffffefffffffffffffffffbffffbffffbfffffffffffefbfffffffffffffffffffff7ffffffffbffefffef6bfffffeffffffffffff7fffffffffffffffffefe7ffffffefffffffffffffffffffffffffdfeffff7fedfffffbfdfffffdffffffffffffffffffffffffff6fffff7fffbffffffffffffffffffffff9fffffff7fedf7ffffffdfff7fffffebffff7ffffdffefffeffffeeefffeffffffff7ffeffdfffbeffffffffffedffebfbf7fffffeffffffefffffffffefff9eefdfffffcbffffffdedffffffffff7ffff7fefffefebffffdf7ffffbcfffffdfefffffbfffffffdfffefffeaeffeefafefdefdffeffdffffffbf6efeffffbbefdffffdeeffffffefff7effbfdfbefdff7fffbffffffffe5feefbffbfeffefeffcfffdef7ffffffefdff7bffbefffefeffeffbdbfbffffffffbbfbfeedffddfefbffedfefffffd6ffeeffff7a76fffeefffbda7fbfedefeffafebeeffffffead7ccefed1b7fbaefa9fb4f5faffeeff678afffbffed6cfaf9bbe75affbbe7e3ebcefedd7bfa9efaabffea72be85fbee57fdcedfde9bf6fcad1cbeddadfdececb2fdafebefefccefffb98debe9fe7e5bfdbdfbfa4dd7fffecbdef5fbebfaf4bb3fbefedfaaa4daeafeed77ffcbefdaf379776fbdbfdadbd49b5fe9fb9bea6ab8deec8aa86eeaf5cee3ee3e9ea0328eba9261aa09062cbddaecc790956d2ae228ece929c212502fcb63398f997f22987deb2ad8d189eb01d8ec9f80b0daf4bb0c8c778e11a1ca4598a6b91e4b6ae9a1eb2238c9bb0aab438538004aa49ebac4ce1f1002c0b28304840c82a851200893a721c198202c00204aa 2204 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH110 : Grid := ⟨9, 1714, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 297, 319, 341, 374, 385, 429, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(0, (.both (.dup 132 (.both (.dup 99 .one) (.add 297 (.dup 198 .one)))) (.add 33 (.both (.dup 165 .one) (.add 759 (.both (.dup 330 (.dup 495 .one)) (.add 99 .one))))))), (9, (.both (.dup 66 (.add 33 (.both (.dup 99 .one) (.add 198 (.dup 198 .one))))) (.both .one (.add 627 (.both (.dup 165 (.dup 495 .one)) (.add 264 .one)))))), (2, (.both (.dup 192 (.both (.dup 64 .one) (.add 448 .one))) (.add 128 .one))), (6, (.both (.both (.dup 150 (.dup 25 .one)) (.add 75 .one)) (.add 325 (.both (.dup 50 .one) (.add 350 (.dup 100 .one)))))), (8, (.both (.both (.both (.dup 7 (.both (.dup 14 .one) (.add 28 (.both (.dup 21 .one) (.add 70 .one))))) (.add 63 (.dup 14 (.dup 56 .one)))) (.add 161 (.both (.dup 140 (.add 7 (.both (.dup 35 .one) (.add 105 (.dup 420 .one))))) (.both (.dup 21 (.add 336 .one)) (.both (.dup 84 .one) (.add 168 (.dup 294 .one))))))) (.add 1001 (.both (.dup 42 .one) (.add 252 (.dup 140 .one)))))), (3, (.both (.dup 20 (.add 4 (.both (.both (.dup 3 .one) (.add 15 .one)) (.add 45 (.both (.dup 30 .one) (.add 90 .one)))))) (.both (.both (.dup 3 (.both (.dup 6 .one) (.add 31 .one))) (.add 1 (.both (.dup 2 (.add 12 .one)) (.both (.dup 54 .one) (.add 110 .one))))) (.add 199 (.both (.dup 24 .one) (.add 80 (.dup 70 .one)))))))], subDigits 0x12fb3fffdffdcfffffdf6ffabf6bb7fffdb7d7fdfffffffffffffffffd7fffffbeff6fafdffdfffffffddffdf7fb7dffeffffffffffffffffffffffebffffffffdbfffffbfdfff77fffffffbffffffffffffffffdffffffffdffffffffdfffbffbfffffffffffffffffffffffffffff76fffffefbffffffefffffeffff7fffffffff7dfffffbffffffffffffffffffffffffffffffffdffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffc 12768 0x20000000000000000000000000000000000000000000000000800000000000000000000000000000000000010002000000000000000000000000000000000004000010000000000000000000000480000000004000000000000000000800080000000400080400004000000010480016010000010c000000800024204100900020044000000004000805100008000201000000000104b00801801020004222104800040804b00104181a009080040aca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH114 : Grid := ⟨9, 1695, 0, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(0, (.both (.dup 66 (.add 33 (.both (.dup 99 .one) (.add 198 (.dup 198 .one))))) (.both .one (.add 627 (.both (.dup 165 (.dup 495 .one)) (.add 264 .one)))))), (9, (.both (.dup 66 (.add 33 (.both (.dup 99 .one) (.add 198 (.dup 198 .one))))) (.both .one (.add 627 (.both (.dup 165 (.dup 495 .one)) (.add 264 .one)))))), (7, (.both (.dup 192 (.both (.dup 64 .one) (.add 448 .one))) (.add 128 .one))), (6, (.both (.both (.dup 150 (.dup 25 .one)) (.add 75 .one)) (.add 325 (.both (.dup 50 .one) (.add 350 (.dup 100 .one)))))), (1, (.both (.both (.dup 50 (.both (.dup 25 (.dup 125 .one)) (.add 275 (.dup 100 .one)))) (.add 500 (.both (.dup 75 .one) (.add 175 .one)))) (.add 875 (.both (.both (.dup 150 .one) (.add 300 .one)) (.add 500 (.dup 175 .one)))))), (3, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.both (.dup 50 .one) (.add 210 .one)))))], subDigits 0x1f77fbfbfffffbedf7ffbebedb6ffe5ffffefffffbdfffb7dbedf67b5fffff6db6dff7fe7ffdfeafefffff7dfffff5ffffffffdffdffdbfffeefffbfeffeffffedffffefdfffefffff7db6ffbffbfffffbdffffffffff7ffffffddfff7ef6fdfffffffffeffeffffffffffffff7ffeebffffffffffff6fffffffffffffffd7ffffffffffffffffffffffffffffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12872 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000800000000000000000000020000000000000000000000000000000000000000000000000000020000000000000800000000000000000000100000000000000000004000000800000000000000000000000000100000000000000000420000020000000000000800000410020100100000900800000004000000020004002104800100c000400200004000200200200000000244040001000040000000000040809001200040040040200000000201040201000000000000001040000001200000040000200000000000040000240000000000200008005000028248311140040008200000000008240048004044208000200000040001a0084a044240040042008048a4080080c808004060068020340040000a0004480544122004800124000900900080901b4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH116 : Grid := ⟨8, 1576, 3, (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), [(2, (.both (.both (.dup 112 .one) (.add 224 .one)) (.add 784 (.dup 560 .one)))), (8, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (1, (.both (.dup 50 (.both (.both (.dup 25 .one) (.add 125 .one)) (.add 275 .one))) (.add 150 (.both (.dup 525 (.dup 350 .one)) (.add 425 .one))))), (7, (.both (.dup 44 (.both (.dup 88 (.add 11 (.both (.dup 22 .one) (.add 198 .one)))) (.both (.dup 220 (.dup 385 .one)) (.add 22 .one)))) (.add 88 (.both (.both (.dup 330 (.add 66 (.both (.dup 33 .one) (.add 297 (.both (.dup 55 (.add 308 .one)) .one))))) (.both (.dup 231 (.dup 594 .one)) (.add 286 (.both (.dup 165 .one) (.add 605 .one))))) (.add 1287 .one))))), (0, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 (.both (.dup 50 (.add 315 .one)) .one)))))) (.add 559 (.both (.dup 100 (.add 140 .one)) .one))) (.add 1119 (.dup 280 .one)))), (3, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.both (.dup 50 .one) (.add 210 .one)))))], subDigits 0x420808a2020855c24c23108c158463108c4210421098872160181c02711871c4d6a178e472ce0a21811d37627080a047d547f144e3ceb75dd777def3fed5753d53ffff36199e57afeff76dc6b57cf7f78f6fadfbdddfe37a677ffce3f7bf738fd7e55fffdfbff5efdfffbffbe9fd7fdfeffffff7fffffffdfeff7fff7ff6f7ffdfffdfffffffffdfdffffffffffffffffff7fd7ffedffffffffffff7fffffffffffffffffffffdfffffeffffffffffffffffffffffffffdffbfffffffffffffffffffefbfffffffffffffffbffffbffffffbfffffffffffffffffffffffffffffffffffffffeffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14336 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001008000000000000000000000000000000000000000000000100000000000004000040100002000000001000004000000000000000010004000000000000000000000001000010000008004004000000000010000800100400000004010140008000240004000004000000100000100080000000001000000490004108000000040840108000000011040540000400800000001120c0100010000000408000401410000410405000000000100004410000020400000020800c500001040120002100211400042100041005000011000a20090a5010014010410404411000000050144210000810029020410008002141001464008a40c91601010010c200900814020408510c14511008000121001100a00543444c00044f5a94a0084522104c24985040868109401500157054d5118010484c81ccad1146550002000804818944d467085042090001480014844309002452212280413c61c15c108522001208690550014e300404680211a78042040411c4565ee5020601190458104c45150380013630efbc18564d00e5544061380d1e563505fd01076528da459440e0041441827d275ae55a55d15950c4fc2a4ac7733ddd014640919c59c402e12473c4153d5e4e1c6655490519a50890104d78c1840a7cb75d9075c3c40ce54c6c2190ed72d11315557bec39e9d4c95cd755de6db1d731cdf6594f7f4d7950f6c7f74776d3fdf5e15f75b5cd5bd28eb9757b7db57df45e3cd75e9dcfb55555d5e75b0cd5c75a57167ff555d7d5bced5e566194cb767d559d4573df75e5ee5956d3555b753597bd45a7d96ef777f558dfd77d531fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH120 : Grid := ⟨9, 1543, 2, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), [(9, (.both (.dup 297 (.dup 99 .one)) (.add 693 (.dup 198 .one)))), (6, (.both (.both (.both (.dup 9 .one) (.add 27 (.both (.dup 36 .one) (.add 108 .one)))) (.add 279 .one)) (.add 567 (.dup 576 .one)))), (3, (.both (.both (.both (.dup 12 (.both (.dup 9 .one) (.add 45 .one))) (.add 3 (.both (.dup 24 (.dup 90 .one)) (.add 186 (.dup 48 .one))))) (.add 381 (.dup 96 .one))) (.add 765 (.dup 192 .one)))), (5, (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 15 .one))) (.add 1 (.both (.dup 8 (.dup 30 .one)) (.add 62 (.both (.dup 64 (.dup 192 .one)) (.add 16 (.dup 80 .one))))))) (.add 511 (.both (.dup 128 .one) (.add 512 .one))))), (0, (.both (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.dup 72 (.dup 270 .one)))) (.add 567 (.dup 144 .one))) (.add 1143 (.dup 288 .one)))), (1, (.both (.both (.both (.dup 8 (.both (.dup 3 .one) (.add 7 (.both (.dup 16 .one) (.add 56 .one))))) (.add 1 (.both (.dup 96 (.add 46 (.both (.dup 48 .one) (.add 240 .one)))) (.both (.dup 1 .one) (.add 4 (.both (.dup 12 .one) (.add 30 (.both (.dup 92 .one) (.add 220 .one))))))))) (.add 511 (.dup 64 .one))) (.add 767 (.both (.dup 256 .one) (.add 384 .one)))))], addDigits 0x4136d36d36d94d36d94db4cb4d36db6d36da6cb4db6d36db6d36d36d36db6db6596db6db6db4db4db6db6d96d36db6db6db6d969b6db4db6db6db65b6db6db6d34d96db4db6db6db6d36db6db6db6d96db6d36db6db6db6536db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d96db6db6db6d36db6d96db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db65b6db6db6db6db6db6db4db6d36db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6d36db6db65b6db6db6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db4db4db6db6db6db6db6db6db6db6d36db6db6db6db6db6db6d36d36db6db6db6db6db6db6db6db6db6db6db6db6d36db4db6da4db6db65b6db6db6db6514db6db6d36db6d34d36db4db6db4d36db6db6db4db4db6db6d36db6d36db6db6db6d26db6d36536db6936db4db6db6d34db4db61b69b6db6db69b69a6d369b6da69a2db69369b69a6db6d24db61b6534 2192 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL126 : Grid := ⟨5, 1379, 0, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, (.both (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 99 .one))) (.add 187 (.both (.dup 33 (.add 77 .one)) (.dup 242 .one))))) (.add 88 (.both (.dup 33 (.add 132 (.both (.dup 121 .one) (.add 264 .one)))) (.both (.dup 66 .one) (.add 297 .one))))) (.add 583 (.both (.dup 176 (.both (.dup 22 .one) (.add 110 (.both (.dup 132 (.add 220 .one)) .one)))) (.add 66 (.both (.dup 495 (.both (.dup 33 .one) (.add 165 (.dup 66 .one)))) (.add 330 .one))))))), (3, (.both (.dup 40 (.add 1 (.both (.dup 6 (.both (.dup 4 (.add 8 .one)) (.dup 22 .one))) (.add 3 (.both (.dup 240 (.add 35 (.both (.dup 80 .one) (.add 520 .one)))) (.both (.dup 65 (.add 30 (.dup 100 .one))) (.both (.dup 27 .one) (.add 123 (.dup 88 .one))))))))) (.both (.both (.dup 18 (.add 2 (.both (.dup 2 (.add 4 .one)) (.both (.dup 15 .one) (.add 87 (.both (.dup 36 .one) (.add 102 (.dup 60 .one)))))))) (.both (.dup 9 (.add 5 (.both (.dup 84 (.add 90 .one)) .one))) (.both (.dup 1 (.add 223 .one)) (.both (.dup 3 .one) (.add 11 (.both (.dup 16 .one) (.add 51 (.both (.dup 21 .one) (.add 49 (.both (.dup 38 .one) (.add 176 .one))))))))))) (.add 299 (.both (.dup 252 (.add 78 (.both (.dup 28 (.add 42 .one)) (.both (.dup 108 (.add 522 .one)) (.dup 126 .one))))) (.both (.dup 128 (.add 84 (.both (.dup 256 .one) (.add 512 .one)))) (.both (.dup 144 (.add 36 (.both (.dup 96 .one) (.add 864 .one)))) (.both (.dup 225 (.both (.dup 15 .one) (.add 150 .one))) (.add 50 (.both (.dup 105 (.add 595 .one)) .one)))))))))), (5, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.both (.dup 10 (.add 30 .one)) .one))))) (.add 7 (.both (.dup 4 (.add 8 (.dup 20 .one))) (.both (.dup 6 .one) (.add 40 .one))))) (.add 49 (.both (.dup 6 (.both (.dup 4 .one) (.add 14 (.both (.dup 9 (.add 11 .one)) (.both (.dup 18 (.add 80 .one)) (.dup 56 .one)))))) (.add 13 (.both (.dup 12 (.add 33 (.both (.dup 4 .one) (.add 32 .one)))) (.both (.dup 25 (.add 17 (.dup 55 .one))) (.both (.dup 9 .one) (.add 112 .one)))))))) (.add 179 (.both (.both (.dup 180 (.both (.dup 12 (.add 60 .one)) (.both (.dup 24 (.add 120 .one)) (.both (.dup 45 .one) (.add 90 .one))))) (.add 9 (.both (.dup 64 (.add 3 (.both (.dup 8 (.add 24 .one)) (.dup 128 .one)))) (.both (.dup 10 (.add 11 .one)) (.both (.dup 28 (.add 161 .one)) (.both (.dup 126 .one) (.add 259 .one))))))) (.add 345 (.both (.dup 480 (.add 75 (.both (.dup 32 (.add 40 .one)) (.both (.dup 64 (.add 200 .one)) .one)))) (.both (.dup 42 (.both (.dup 240 (.add 243 .one)) .one)) (.add 15 (.both (.dup 20 (.dup 160 .one)) (.add 36 (.both (.dup 45 (.add 54 (.dup 270 .one))) (.both (.dup 64 (.add 320 .one)) (.both (.dup 162 (.add 558 .one)) (.dup 180 .one))))))))))))))], addDigits 0x11450515550545d8e8ce6b628209b5f551155114041000ae400004066040861025264b0b5495608fc96f930569a3d0f3f7dd4c55fb2dd76dfcb7ef272cffbfdf7d7d567e5fbff8d794d57e3cdb45bfa96115dcf7f71163d7fd559343f400000000000000000000000000000000000000000000004040024000000004000000000400000000000000000000000000000000000000004000000000108000000000800000040080000000900000000000004200800804800000400000000000020000000200001022000000000000000000000000000000000000004000100000804048024000800004000000000400000000000000000002000000000000004000004020108000108020080800800000040080200000900000800040004200800024800800400000000000000000000200221006000000000000004000004004000000000011c5051555054558288669268209b5f151155114001000ee000004066044a41065264b0b5495208fc92f930769b3c073d7d544157b2dd769fc17cf272c4fbfdf7d7d165e1dbf78d79055763c9b45bfa96115dc77f71161d7dd459153f7ffed7dfffff5bffdbfdf6bffdb4ff7c6ba5aea2aa89a25173194956d76020a8eeaaaeafbebed119ffdf3f99dbf71cf52d9b4f48b289f7026906cd0965c2f0c082293a804d2289203480090c10040008282098180400328630a80c324ba00169ce8220808269828028a24a800000200000000000000000000000000000000008000000000000000008040000000000100001 6444 0x200000000000000401200000000008000000000002002010000000040000201800048040000204804002401008448241248c6592846ca4130c464124c3004008494190411250604820201a000080000404200002000000200048002040208449002080492964c2f0c282adbe806d228ca43682090c522400492c649a280000320430a88e734ba0096dce820c80a269828328a04b80024014084486412ca867d3806ea71b0dda1f759f511455e3c976d3fb70ff5735315f515081412ae028004266044e6106da6c94f56dd249fdb2f978d7fffed7fdff7f7bf7ffffffbff5fdffffb4ffffb7fffbfdebdbf7ffffb7df7ffbfffffffffffff7ffffffdffdd6ff9effc00108200000a40024020944024b0882800a0008052200200000008108048002000040100041240200208000200082088000000204200001000202a00000200000020020200001000001048160000201040a0002000040028220104000040c00202014002c8040000a048040bffffbfffffbfff7fbffbffffffffffff7fffff6fffff7fbfb7fdbbfffffffbfffffffffbffffbfff7ffffffffb9dffbbff7fbfffffbfffffb7ffed7fefef7fdff7f7ff7dfffffbff7fdffffb7fffff6fbfbfffbdff7fffdb7df7fbbfffff7fffffffbffdfffdffddeff9ffffdbfeff7bb79bedb739a2d7b935becf3a1aa8a38efaba238360d1c858f04a48edea0ffbf3efff11fdfffbd99ffb59ef9a5dbcf0a962bb627d90687ae923d0f3f7dd2c57f92dd735bcb7ff6f3aedbffbed39f67d7240acd7bcf77f18cb45ff692317dd37f5d967d7ef75df57fffffffffffffffffdffdfefffdfefffffff9fff7feffffdfffffff7ef7fbffffffffbfefffbedffffffffffffffffffffffffffffbfffffefffdff7fffffffffffffffdffffffffffffffbfedffffffffff7fffdfffffffdffffeffffffffbffffdfeffffb7fbffffdfb7fbffdbfeff7bb7dbedb779a6d7b9359e4f239b6db2cbfbfffb6baebaaeda79bb3dbcfe5eeef7ffefffbdffffdfffbffdfff77bf5fbfdf7db6db4ffdb6d0090000000000000000000000000000000000000000000012dff5000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH111 : Grid := ⟨8, 1544, 0, (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), [(3, (.dup 960 (.dup 320 .one))), (0, (.both (.dup 231 (.both (.dup 77 .one) (.add 154 .one))) (.add 539 (.both (.dup 462 (.add 77 (.both (.dup 77 .one) (.add 231 .one)))) .one)))), (1, (.both (.dup 66 (.add 33 (.both (.dup 99 .one) (.add 198 (.dup 198 .one))))) (.both .one (.add 627 (.both (.dup 165 (.dup 495 .one)) (.add 264 .one)))))), (7, (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.both (.dup 210 (.both (.dup 56 .one) (.add 336 .one))) (.add 161 (.dup 525 .one))))) (.add 1113 (.dup 280 .one)))), (8, (.both (.both (.dup 20 (.add 5 (.both (.dup 10 (.dup 50 .one)) (.add 5 (.both (.dup 40 (.add 105 .one)) .one))))) (.both (.dup 210 (.add 100 (.both (.dup 105 .one) (.add 525 .one)))) (.both (.dup 40 (.dup 235 .one)) (.add 355 (.both (.dup 80 (.add 120 .one)) (.dup 360 .one)))))) (.add 1115 (.both (.dup 140 .one) (.add 320 .one))))), (4, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.both (.both (.dup 100 (.add 140 .one)) .one) (.add 560 .one)))))], addDigits 0xc214022480064021a001801050018202244e2c00625340334918420b00140914531100020040f80050119840080d1040c101167401f0000f02804c008c04848934080800864829036128100a600202140816e0b048320249004c4a004b2110800174256221d69934006982800825305019d0312013120080680c26103212851c844088234c23b268092ae86089034484184650cd03844a0ca613104322caa351665b6d450e19301cc3b18691b9b396a0d28a48b2a626a4a6048e50ccd0c7229322c373400186202d5a7a7cc845240009ae6b88668ec8b6805f249a064c1728b6df4a479e9b22c0b723a66efde7ef26a3ac949c6f74f95d25b7952df6533fb3eb178e59e578644cbbd858098465fb6baabfe9ab208f59855fcf2ab2f7fe7efac5e3693e6ab2d271695dcd24ba6cfaf6e46e7ad4186538e5de8ee3dfdbd656f64dda732de33d6b939b675942ffc7ff7afef5f5775ed4c0cfefdede579afe6fdff704f3579fc3ede6c4dfd73ed2edd65f4cf96a7f95adb9ffdbef7d75eedd3fd5dbdddfedf5dfdfbffff747deff5fe6ddf9f97ff7fefeffed3bfbf79ffbfffbffff77dbdebbfff7fdfdddfdfbd1bfee6ddb7fc7fe7fddf4fbcfffffece1fffefbf7fbbeff7ed7f7b5cfffffbf7f77bfefd7bdfef5f5c7fefefff2b7bf7fb3f735af761abd7ff63def37bfe67fefb7fdddfffffef7fcfefdedf7fdeedfe6effdff37ffeffdffffebf7ffffbfdfefdffff7feb5fba6dfffdffddff7f77fff73fdf6df7c7f9dfff77b777effdd7bfffff7ffdffbfffeffffffffeff7f7fbdfffdffedf5feefffc77dfe3f7ef59bff7dde57fcff3fffaffdfefffd75fffb9bfff7efdf7ffffdd1fffdf3f7f7ffff7ed7fe3ffdffffffffbeff57fdff7f7ffffffff7dff6f7cfd7dbffff7fffdff7fdfefb7fdff7ffff7ffffffdfffbef7ffff7ffbffffdefdffffddfffef7df7ffffffffffff3f477ff7ffd7fffff7ff7ff7ffff5f5f7fffffffffbfdfffffff7fffffffd7f7f7ff7fffffffffffff7fff7fffdf7ffff7fdfffffde77fffbff7ffffffffffffffff77ffffffff7ffffffffeffffffff7ffffff7f7ff7ffffffffffff7ffffffffffffefffffdffdfffffffff7ffff7ffff7ff7fffff7fffffdffff7fdffd7ffffffffffdfffffff7dffffffdfffdffffffffffff7ffffffffffffffdffdfffffffffff5fff7fdfffffffffff7f7ffffff7fffffff7ff7fffffff7ffffffffffffffffbfffffff7fffffff7ffffdffffffffffff7fdffffffffffffffffffffffffffff7ff7fffff77ffffff7ffffffffffffffffffffffff7ffffffffffffffffeff7fff7ffffffffffffffffffbffff7f7ffffdffff7ffffffffdffffffffffffffffffffeffffffffffffffffffffffffffdffffffffffffffdffffffffffffff7ffffbfffffffffffffffffff7fffffffffffffeffffffffffffffffffffffffbffffdfffff7fffff7ffffffffffffff7ffffffffffffffffdfffff7ffffffffefffff7fffffffffffffffffffffffffffffffdfdffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdff7ffffffdffffffffffffffffffffffdfdfdfffdffffffffffffffffffffffffffffffffffffeffffbfffffffffffffffffffffffffffbfffffffffbf7ffffffffffffffffffffff7ffffff7ffffffffffffffffffffff7fffffbfffffff7fffffffffefffff7ffffffffffff7fffbfeffffffbffffffffffff9ffffd7dfffbffffffff7fffcfffffdfdffffffff7fffffb77dfeffff7fffffff7ffff7fffbffff7fffffdf7fffff7efd5ff7f3fbffffdffefdfff5ffffefffdf7effffff9dffffffdfffeeedeefffffddbff7fdfd7f7fffff6e775e5d6f4eff3ff7fd7ed3f5b73fc9f77ffff1e7f6b59b7f6ef3fdffffcff7fddffdffdeadbf7f4edffffdffffef7fffff7cff9efefdcfdbffbfffbb7fb75deffeffedfeffeadfefb77fd4f4f24cfbbefb19775ebfbbfdb7b53dd5aff63bfccb7ddbdffd9f8fcfb3fd3073e5dddde06ecbde3fcb7fea55fb6f7feff4b9f33beebffebf7f56e6df12cbfe0d5ffdfab7d3ddb7e9b63f56a8deb9ae3f5efdac9671fccfd84f5d98ff77d9d3844fa1ab7cc58be48d5a2842d46246c03e6419c0734139ee96d5fd471e8985a005da837db15691534db3488ca4168c0408420811601cb3193c0931140f496074ca023c40d9d0514012408c05e840d94004480252800132016ec4429001920002a8061400422000220028a000a640001008 772 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL121 : Grid := ⟨8, 1377, 0, (11, [0, 11, 22, 33, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), [(0, (.dup 1001 .one)), (2, (.both (.dup 55 (.both (.dup 330 (.add 44 (.both (.dup 110 .one) (.add 715 .one)))) (.both (.dup 22 (.both (.dup 11 .one) (.add 264 .one))) (.add 165 .one)))) (.add 121 (.both (.dup 396 (.both (.dup 44 (.add 132 .one)) (.both (.dup 66 .one) (.add 264 .one)))) (.add 22 (.both (.dup 308 (.dup 726 .one)) (.add 462 (.both (.dup 77 .one) (.add 275 (.dup 165 .one)))))))))), (3, (.both (.dup 20 (.add 3 (.both (.dup 3 (.both (.dup 1 .one) (.add 8 .one))) (.add 6 (.both (.dup 40 (.both (.dup 10 .one) (.add 90 .one))) (.add 6 .one)))))) (.both (.both (.dup 42 (.add 2 (.both (.dup 3 .one) (.add 11 (.dup 112 .one))))) (.both (.dup 16 (.add 1 (.dup 94 .one))) (.both (.dup 14 (.add 174 .one)) (.both (.dup 22 (.add 41 .one)) (.both (.dup 38 (.add 89 .one)) .one))))) (.add 199 (.both (.dup 56 (.both (.dup 24 .one) (.add 248 .one))) (.add 43 (.both (.dup 160 (.add 157 (.both (.dup 240 .one) (.add 720 .one)))) (.both (.dup 4 (.add 77 .one)) (.both (.dup 107 .one) (.add 269 (.both (.dup 188 .one) (.add 384 .one)))))))))))), (8, (.both (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 9 .one))) (.add 20 (.both (.dup 10 (.add 29 .one)) (.both (.dup 75 .one) (.add 231 .one)))))) (.add 8 (.both (.dup 180 (.both (.dup 5 (.add 126 .one)) (.both (.dup 9 (.add 27 .one)) (.both (.dup 81 .one) (.add 231 .one))))) (.add 6 (.both (.dup 70 (.add 20 (.both (.dup 7 .one) (.add 245 (.dup 98 .one))))) (.both (.dup 47 (.add 13 (.dup 100 .one))) (.both (.dup 15 .one) (.add 57 (.both (.dup 32 (.add 120 .one)) (.dup 48 .one)))))))))) (.add 503 (.both (.dup 8 .one) (.add 21 (.dup 35 .one))))) (.add 639 (.both (.both (.dup 28 (.add 32 .one)) .one) (.add 160 .one))))), (5, (.both (.both (.both (.dup 2 (.add 4 .one)) (.both (.dup 3 (.add 8 .one)) .one)) (.add 14 (.both (.dup 1 (.dup 5 .one)) (.add 13 .one)))) (.add 62 (.dup 42 .one))))], subDigits 0x1 13824 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH113 : Grid := ⟨9, 1615, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 319, 374, 429, 451, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573]), [(2, (.dup 320 .one)), (9, (.both (.dup 396 (.add 33 (.both (.dup 66 .one) (.add 858 .one)))) (.both (.dup 495 (.add 297 (.dup 330 .one))) .one))), (0, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 495 (.both (.dup 99 .one) (.add 330 .one))))))), (7, (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 (.dup 210 .one)) (.add 255 (.dup 120 .one)))))) (.add 625 (.both (.dup 90 .one) (.add 490 .one))))), (6, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.dup 140 .one)))), (3, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 6 (.both (.dup 7 (.add 18 .one)) .one)))) (.add 7 (.both (.dup 20 (.add 12 (.both (.dup 30 .one) (.add 60 .one)))) (.both (.dup 2 (.add 6 .one)) (.both (.dup 48 .one) (.add 104 .one)))))) (.add 139 (.both (.dup 15 (.add 20 .one)) (.both (.dup 24 (.add 60 .one)) .one)))) (.add 279 (.dup 70 .one))))], subDigits 0x848a8080400809908004880d08c24080850a2180a2051b80c31288a8c2e9a09102119081010298019120f941e981f982da91d9a50955a8d769ea915faff54886b7fbed5b5d1de769feaae7abbf5fbcf7db9bdf7fcddbbdffb5cdfdb9ecf29cd7bbebd77ffdb9effffdfdf3dff7def5ffebffedffbdbff7dffef9efbffd7dffdbffdefbffcefe7fffbfff7fffeff9f7ffffffffefefffffffefefffffffffffffdfffffffffffffffffdfffbfffffffffffffffffbbffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12932 0x80000000000000000080000000000000000800200000000000000000000000022090000020400201802008000002a80600080020000402002a928aa0280208000004880840000000004824402000828801884a418841e03248040298404897639ce429940a4a10c088622b2528078222a1a22202108c804bdca635b17b5bf49549edfcdebdbfff54fb580c36a913ff43bff0fd6b93de54bb092bd6f9acd67bdd5bed64384ab5ceff5edfd7fdfe7fff80000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH112 : Grid := ⟨9, 1615, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 319, 374, 429, 451, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529]), [(2, (.dup 320 .one)), (9, (.both (.dup 396 (.add 33 (.both (.dup 66 .one) (.add 858 .one)))) (.both (.dup 495 (.add 297 (.dup 330 .one))) .one))), (0, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 495 (.both (.dup 99 .one) (.add 330 .one))))))), (7, (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 (.dup 210 .one)) (.add 255 (.dup 120 .one)))))) (.add 625 (.both (.dup 90 .one) (.add 490 .one))))), (6, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.dup 140 .one)))), (3, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 6 (.both (.dup 7 (.add 18 .one)) .one)))) (.add 7 (.both (.dup 20 (.add 12 (.both (.dup 30 .one) (.add 60 .one)))) (.both (.dup 2 (.add 6 .one)) (.both (.dup 48 .one) (.add 104 .one)))))) (.add 139 (.both (.dup 15 (.add 20 .one)) (.both (.dup 24 (.add 60 .one)) .one)))) (.add 279 (.dup 70 .one))))], subDigits 0x400809908004880d08c24080850a2180a2051b80c31288a8c2e9a09102119081010298019120f941e981f982da91d9a50955a8d769ea915faff54886b7fbed5b5d1de769feaae7abbf5fbcf7db9bdf7fcddbbdffb5cdfdb9ecf29cd7bbebd77ffdb9effffdfdf3dff7def5ffebffedffbdbff7dffef9efbffd7dffdbffdefbffcefe7fffbfff7fffeff9f7ffffffffefefffffffefefffffffffffffdfffffffffffffffffdfffbfffffffffffffffffbbffffffffffffffffffffffffffdfffffffffffffffefffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 12932 0x80000000000000000080000000000000000800200000000000000000000000022090000020400201802008000002a80600080020000402002a928aa0280208000004880840000000004824402000828801884a418841e03248040298404897639ce429940a4a10c088622b2528078222a1a22202108c804bdca635b17b5bf49549edfcdebdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL114 : Grid := ⟨7, 1430, 0, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 511, 524, 575, 599, 639, 674, 799, 809, 899, 944, 1079]), [(0, (.dup 1001 .one)), (7, (.both (.dup 105 (.both (.both (.dup 14 (.dup 63 .one)) (.add 28 (.both (.dup 28 .one) (.add 70 .one)))) (.add 938 .one))) (.add 7 (.both (.both (.dup 28 (.both (.dup 14 .one) (.add 210 (.dup 126 .one)))) (.add 301 (.both (.dup 21 (.add 189 .one)) (.dup 252 .one)))) (.add 1106 (.dup 14 .one)))))), (6, (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 30 (.dup 40 .one)) (.add 13 (.both (.dup 6 .one) (.add 66 .one))))))) (.add 7 (.both (.dup 20 (.add 8 (.both (.dup 4 .one) (.add 34 (.both (.dup 30 .one) (.add 90 (.dup 260 .one))))))) (.both (.dup 56 (.both (.dup 48 .one) (.add 192 .one))) (.add 6 (.both (.dup 1 (.add 210 .one)) (.both (.dup 34 .one) (.add 161 (.both (.dup 40 (.add 425 .one)) (.both (.dup 128 (.add 145 .one)) .one)))))))))) (.add 799 (.both (.dup 96 .one) (.add 320 (.both (.dup 14 .one) (.add 80 (.both (.dup 80 .one) (.add 200 .one))))))))), (4, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) (.both (.dup 15 (.add 43 .one)) (.both (.dup 24 (.add 79 .one)) .one)))))) (.add 7 (.both (.dup 8 (.both (.dup 12 .one) (.add 64 (.dup 40 .one)))) (.add 6 (.both (.dup 14 (.add 26 (.dup 16 .one))) (.both (.dup 22 .one) (.add 82 .one))))))) (.add 125 (.both (.dup 48 (.add 18 (.both (.dup 6 (.add 18 .one)) (.both (.dup 96 .one) (.add 192 (.both (.dup 176 .one) (.add 384 .one))))))) (.both (.dup 54 (.both (.dup 108 (.add 144 .one)) (.dup 684 .one))) (.add 9 (.both (.dup 200 (.add 25 (.both (.dup 192 (.add 288 .one)) .one))) (.both (.dup 5 (.dup 180 .one)) (.add 89 (.both (.dup 4 (.add 28 .one)) (.both (.dup 15 (.add 181 .one)) (.both (.dup 19 .one) (.add 56 (.both (.dup 81 (.add 206 .one)) .one))))))))))))) (.add 944 (.both (.both (.dup 12 (.add 15 .one)) (.both (.dup 63 .one) (.add 135 .one))) (.add 175 (.both (.dup 14 .one) (.add 140 (.both (.dup 20 .one) (.add 84 .one)))))))))], addDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000000000000520500000010410400000000104000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000100000000000000000000000000000010000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000004004020004000adfaebfedfefbef956aaaaffeeb046a2000110002a86404006000804002080000020008000106004080020000000010000000000080004000000000000004000000080000800004044024000400000020000000120006022400006000030c048ac68e02401e9aaaec6662fff0000100120000000000000000101000000000001000004000000000000000000000040000000000040000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000001000000040000000000000000000000000000000040000000000000000000000000000000000000000040000000000000080000000000000000004001000000000000000000000000000000000000000000000000000000000000040020000000000000000004000000000000000004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a9555500000ab95dfefeeffed579bbbbf9fff7fbffdf7fffffdfbf7fffef9ffbb7ffdfbffffffefffffffffffffffbffffffffffffffffffffff7ffff7ffffdbffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffbfbffffffffffff7ffffbfbbfdbfffbfffbffcffffbffedfff9fddbffff9ffffcf3fb743971bdbfe12551119999 1740 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL117 : Grid := ⟨10, 1242, 0, (9, [0, 2, 3, 4, 5, 6, 8, 9, 13, 14, 17, 20, 26, 27, 31, 34, 44, 47, 53, 63, 69, 79, 89, 104, 119, 125, 127, 134, 139, 159, 167, 191, 209, 215, 223, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 447, 479, 485, 503, 511, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 1133, 1151, 1214]), [(10, (.dup 800 .one)), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (7, (.both (.dup 1 (.both (.dup 18 (.dup 7 .one)) (.add 5 .one))) (.add 14 (.both (.both (.dup 16 (.both (.dup 6 (.add 32 .one)) (.dup 64 .one))) (.add 19 (.both (.dup 25 (.dup 115 .one)) (.add 5 (.both (.dup 10 .one) (.add 88 (.both (.dup 24 (.add 128 .one)) (.both (.dup 34 .one) (.add 72 (.dup 124 .one)))))))))) (.add 784 (.dup 208 .one)))))), (4, (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 .one)))) (.both (.dup 26 (.add 3 (.dup 60 .one))) (.both (.dup 53 .one) (.add 119 (.dup 90 .one)))))) (.add 4 (.both (.both (.dup 135 (.both (.dup 18 (.add 22 .one)) (.both (.dup 54 (.add 184 .one)) .one))) (.add 11 (.both (.dup 7 (.add 19 (.dup 21 .one))) (.both (.dup 48 (.add 16 (.dup 160 .one))) (.both (.dup 54 (.add 65 .one)) (.both (.dup 85 (.add 304 .one)) (.dup 488 .one))))))) (.add 891 .one))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 2 .one) (.add 18 .one))))) (.add 8 (.both (.dup 3 (.add 6 .one)) (.dup 21 .one)))) (.add 34 (.both (.dup 8 (.add 5 (.both (.dup 2 .one) (.add 16 (.both (.dup 12 (.add 44 .one)) (.dup 16 .one)))))) (.both (.dup 21 (.add 25 (.both (.dup 3 .one) (.add 45 .one)))) (.both (.dup 1 .one) (.add 10 (.both (.dup 9 .one) (.add 25 .one)))))))) (.add 127 (.both (.both (.dup 18 (.add 16 (.both (.dup 6 .one) (.add 48 (.both (.dup 27 (.add 33 .one)) .one))))) (.both (.dup 40 (.add 7 (.both (.dup 5 .one) (.add 25 (.dup 56 .one))))) (.both (.dup 35 (.add 61 .one)) (.dup 152 .one)))) (.add 172 (.both (.dup 60 (.both (.dup 24 .one) (.add 180 (.dup 360 .one)))) (.add 15 (.both (.dup 35 (.both (.dup 115 (.add 210 .one)) .one)) (.add 21 (.both (.dup 5 (.add 64 .one)) (.both (.dup 9 (.add 231 .one)) (.both (.dup 30 (.add 264 .one)) (.both (.dup 42 .one) (.add 112 .one))))))))))))))], subDigits 0x1 11888 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH125 : Grid := ⟨11, 1693, 1, (0, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 187, 209, 220, 264, 286, 297, 319, 374, 385, 451, 484, 539, 583, 649, 682, 759, 814, 913]), [(4, (.both (.both (.dup 108 .one) (.add 162 .one)) (.add 648 (.dup 270 .one)))), (1, (.both (.dup 729 (.dup 324 .one)) (.add 81 (.dup 405 .one)))), (11, (.dup 429 (.both (.dup 143 .one) (.add 286 .one)))), (0, (.both (.dup 77 (.both (.dup 308 .one) (.add 616 .one))) (.add 154 .one))), (9, (.both (.dup 88 (.both (.dup 55 (.dup 11 .one)) (.add 286 (.dup 165 .one)))) (.add 22 (.both (.dup 495 (.add 165 (.both (.dup 55 (.add 77 .one)) (.dup 297 .one)))) (.both (.dup 22 .one) (.add 198 (.dup 363 .one))))))), (2, (.both (.both (.dup 5 (.both (.dup 10 .one) (.add 25 .one))) (.add 40 (.both (.dup 10 (.add 15 .one)) (.dup 45 .one)))) (.add 100 (.both (.both (.dup 30 (.dup 75 .one)) (.add 165 (.both (.dup 45 .one) (.add 150 (.both (.dup 90 (.add 120 .one)) .one))))) (.add 705 (.dup 135 .one))))))], addDigits 0x1a2d55eab773aadc16ba596bab45a8ad37a2979efbc3686f9d2d9df6b3f25bc2d9586fb1e2ad36d6fd1a8b677ea944e9f736a8cd5e9a794adf85ecbd543b15d8f3537020000000000000000000000000000000000012ad496ab9cc8c3e0ebef7dacb573e2ce7eaf4d6ae9cbe8bd57bac14e9b1368aa4decbf96aad4dabbfb68ef748dbd76b7e5ff89477fe84d67f73f8ef5ceea6feaaccdb1f596aa165a3fd36a49956fb597ee30defba56fbd7caea633a7d3defadd6bed57ec9932bbdd5ad9c9ffff3dcb9d7672fdf88f577f270cbefd77a7c35ebbdf6fadd56bb5345a2e42dfeb684d75e93c36ae7458dbd52e09dcadb9fea3f1ceba3d28e7fde9d95baed55b6f7769ad47b39dd6be595e9bd543eb2ca8b552f3d0daba3739626d292bf7ee595ebbfab90ff7a3b4f6cb77d6bfd97baf749ef554aedf5bdf4 8124 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH108 : Grid := ⟨8, 1478, 0, (11, [0, 33, 99, 132, 231, 297, 495, 627]), [(0, (.both (.dup 715 (.both (.dup 286 .one) (.add 429 (.dup 143 .one)))) (.add 143 .one))), (2, (.both (.dup 198 (.add 33 (.dup 66 .one))) (.both (.dup 495 (.dup 132 .one)) (.add 1023 .one)))), (8, (.both (.both (.both (.dup 5 .one) (.add 15 (.both (.dup 20 .one) (.add 60 .one)))) (.add 155 .one)) (.add 315 (.dup 320 .one)))), (5, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 15 .one))) (.add 1 (.both (.dup 8 (.dup 30 .one)) (.add 62 (.both (.dup 64 (.dup 192 .one)) (.add 16 (.dup 80 .one))))))) (.add 511 (.dup 128 .one))) (.add 1023 (.dup 256 .one)))), (3, (.both (.dup 80 (.add 5 (.both (.both (.dup 30 .one) (.add 70 (.dup 160 .one))) (.add 630 .one)))) (.both (.both (.dup 15 (.both (.dup 10 .one) (.add 40 .one))) (.add 175 (.both (.dup 120 (.add 180 .one)) .one))) (.add 955 (.dup 320 .one))))), (1, (.both (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 99 (.dup 22 .one))) (.add 154 (.both (.dup 132 (.add 33 (.both (.dup 22 .one) (.add 66 .one)))) (.both (.dup 11 .one) (.add 275 (.both (.dup 33 (.add 55 .one)) .one)))))) (.add 649 (.both (.both (.dup 44 .one) (.add 132 (.both (.dup 66 (.add 198 .one)) (.dup 88 .one)))) (.add 660 .one)))))], addDigits 0x217144160f021bd081314415c0dd00c6c4cc74410469ea81d0b373851d754b5471585d1182ee9d505154f43d7619bf16554504935835a3d55755517d5437d5130dd7949e57760c11d6ef3c43dfbdb96bb0fc474d77d5516f957673cf3565dafc9ed6ff5173d7dfd9ffadff7455ff74f637fdfcf9ff57f95d5fd1fedf9bffdff9bfdd3c77fff79ff7db5b55ffc15fadfd576ecff6ef7ef37dfbb71df5f7de7ff65d98ffed1cf6effffbedf3bb75f37fdd7efd7ffff7fd7ffe5f7ffff775dc9ff7f7f76fff3ff757eddd55fd7fc7ff7dff5ff7defdff575dfff7ffff9f5ffffff7fffe57fedbffef9b7bdeff5b75f7fffccfdb7dddff27fdffff37d7b5ffc9f7f7dd6dffdbfffeffffffdfdff6dbff5edfffb77d7fbbbdfde5f5fffffbfdf7cb7ddfdbfdfffd8ddf7fd7fff3ff97fffdfbf7dffeffff7dff57ffffff9f7bff57fbffff5ff7dffff5dfff7df3ffffbffff7dffdfdff7ffff77ffff7f73ff5fff7ffddff76d7ffffffdff6ffdfdffff717ffffbfdfffff5fffdffff7bfffffffffbffd7fd4ffff7f6fdfffffffffaffffff7ff57bffffdfffdfdefffffffffffffff7ff7fdf7ffffffffdffbef7fdfffffdffff87ffe7ffffff7fdffff9ffffff5fdfd7dffdffe9ffdfffffcf77f7d79fffffdf7ffffffffefbfffffffff77fddff7f7ffbfcf7dffffd7fedfdb7dff7ffffdfbfff7dff7dff7ff5f7ff7f7dff5f9fdfffdef77ff7fef7fdfffff73fffb7fffff7fffff7df55fffffdffff57ff7ffffffb7feffbffffffffddffdffd7fffffff7fdfffdf7dffffff7ffdfff77ffffffffffdffffdfdfeffffdffffff74fffffffffffffffdffffffffdfffffffffffffdffff5dffffffff5ffffffffdffffffff7fffffffffeffffffffffffbfffffffffffffffffff7ffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffff7d7fffddbfffffffdf7ffffffff5fffffffffffffbfffffffff7ffffffffffffffffffffffffffffffffffffdfffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffff77ffffffffffffffffffffffffffeffffffffffefffffffb7dffffffffffffdfffffffffffbffffffbfffffffdffffffffffffffffffffffffdfbffffffffffffffffffffdfffffdffffdfff7fffffffffbfdffff7dffffffffdfffffffffffffbfdff5fff7ffffffffffffffffffffffffffffffffdfffffffffffddfffffffffffffffffefffafffffffffdfffffdbfffeffbddfffff7ffffefffbfffffeffbfffffffdfe9fffffffdf7ffffddfffffbffffffffeebffffffffeffffff8ff7fffffffffffffffdfdeffbffffbfffffffffbffbfffbfffff7ffffffefff7ffffdfffffffffffff7fffffffbff7efffbbcffffedfffffd7efffffef6bfefff7fffefb7be7ffffeff4bffe76ff91ffffffeffff79e17fefbff8bc77bfffdf7faf6fcfffb6efb3daf7efbfd9cdfebcff7f7fb2bbffce5ef7ad98ef7dfddd7b7ed8f75edf4bfa2c7b3a7def33e8fb6e8fed1d7b5ff7fbabe87abf6fe5bef75ee1f3bbd1b99e3dbebc5d96f7bef7127d6f7dedb8b6abda445a7fef6cb0c5901ea2f8853f4e202b1ca71c151ac45a028723c9c0c0a010b66098120320680c2896 376 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH121 : Grid := ⟨9, 1634, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 385, 429, 484, 517, 539, 605, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(0, (.both (.dup 396 (.both (.dup 297 .one) (.add 891 .one))) (.add 99 .one))), (3, (.both (.both (.dup 270 (.dup 45 .one)) (.add 135 .one)) (.add 585 (.dup 90 .one)))), (5, (.both (.both (.dup 160 (.both (.dup 32 .one) (.add 112 .one))) (.add 16 (.dup 32 .one))) (.add 592 .one))), (6, (.both (.both (.dup 63 (.dup 21 .one)) (.add 147 (.dup 42 .one))) (.add 399 (.dup 105 .one)))), (9, (.both (.dup 45 (.add 9 (.both (.dup 27 .one) (.add 162 (.dup 135 .one))))) (.both (.both (.dup 378 (.add 63 (.both (.dup 54 .one) (.add 180 .one)))) (.both (.dup 27 .one) (.add 135 .one))) (.add 891 (.both (.dup 108 .one) (.add 360 .one)))))), (8, (.both (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 .one))) (.add 75 .one)) (.add 85 (.both (.dup 40 (.add 30 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 (.add 15 (.dup 210 .one))) (.dup 270 .one))))) (.add 555 (.both (.dup 70 .one) (.add 280 .one)))))], addDigits 0x2012410402402092090090400410002400490090482410490092082400400480080482492492492090490402000492010090092492000490492492492410410090092410492492490412092090480090490492492492490482412000402092492490492490412410490412090412412492082092012412480410492092492492492492492492092492410490492490490492492492410412412492492492492492492492082490492092412492482492482490480492492492492492492492492492492492492490492412492492492412492490482412492492490492492492492490492492492412492482492492492492492492492490492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492490492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492092492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492012492492490092492492082492492400492092492410492492000482492480010482490090090092402092012490402480490002492492480410402490002 3408 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH118 : Grid := ⟨8, 1407, 4, (0, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715, 825, 935, 1100]), [(1, (.both (.dup 120 (.both (.dup 40 .one) (.add 400 .one))) (.add 1240 .one))), (8, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (0, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.dup 54 .one)))) (.add 9 (.both (.dup 45 (.dup 297 .one)) (.add 234 .one)))) (.add 495 (.both (.both (.dup 90 (.add 126 .one)) .one) (.add 504 .one))))), (3, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.dup 54 .one)))) (.add 9 (.both (.dup 45 (.dup 297 .one)) (.add 234 .one)))) (.add 495 (.both (.both (.dup 90 (.add 126 .one)) .one) (.add 504 .one))))), (2, (.both (.dup 42 (.add 14 (.both (.both (.dup 7 .one) (.add 21 .one)) (.add 189 (.dup 168 .one))))) (.both (.dup 630 (.add 119 (.both (.dup 189 .one) (.add 504 .one)))) (.both (.dup 7 .one) (.add 28 (.both (.dup 35 (.add 70 .one)) (.dup 154 .one))))))), (7, (.both (.both (.dup 11 (.both (.dup 22 (.dup 44 .one)) (.add 88 .one))) (.add 121 (.both (.dup 66 (.both (.dup 11 (.add 22 .one)) (.dup 132 .one))) (.add 44 (.both (.dup 11 (.add 121 .one)) .one))))) (.add 374 (.both (.both (.dup 198 (.add 11 (.both (.dup 33 (.add 66 .one)) .one))) (.both (.dup 55 .one) (.add 143 (.dup 88 .one)))) (.add 385 (.both (.dup 396 (.add 22 (.both (.dup 66 (.add 132 .one)) .one))) (.both (.dup 11 (.add 110 .one)) (.both (.dup 77 (.add 385 .one)) .one))))))))], addDigits 0x418fd6f8675d926ea73868cee754ff369fe757bf047365beba4fdc7fb4cc9e29b7e955c7cf3e8ec7f77ddb7db6db64bf3f7b5fda6dd7dfed35dfe676cf7f75dffdb4da21b7bb5dbfba6ff79f7df6be7cb3cfad75d5cff7cfcf2ef9fdfd1f6deffeddfff77febfb9ff7d7797fdbfffeff4deedf7bdffffdb7fffde7f77dffffdd3cfbf9bdff7f3fffede7cb7dfffffdbfefe7fdffef3ffe1ff7fffff7fb7dffdffffffffffcffeffffbfffff3fffffeffffdfddbfffffffdf5f7ffbffffdffff5ffffefff7fff7fedffdfff8feffffffffff7fffddfdfffdfffffbffbfffffffffbff7dfffffdffff7fbeffffdefffdf7d7ffffffffffdf7ff7ddffffdffdffffffffff7ffffffffffffdf7dffffffffff7fdfffffff7ffff7ffffffffffffff6fffdffdf7fffffffffdfffffffffbffbffffffffff5fffffffffffffffffdfffffffffffffffffffffffffebffff7fffdfefffffffffff7ff7ff7fffff7fbfffffffffffffffffffff7fffff7fffdffffffffffffff7ffffffffff7dffff7fffffffffffffffffffffffffffffffffffefffff7fffffffffdf7ffffffff7fffffffffffffffffffffdf7dfffffffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf7fffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffdfffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffffffdfffffffffffffffffefffffdffffffd7ffffffffffffff7fffffffffffffffffffffdfffffffffffffffffdffffffffffffffffffffffffffffffffffffffff7fffdfffffefffffffeffffffffffffdfffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfdffffffffef7fffff7ffbfffdfffffdffff7fbfffefffffbfffffffffffeffffffffffffdfffffffffffffffff7ff7ffffdfffffffffdf7df7ffffffffbfffffff77fffffff7fffffffffffffffffffff7fffff4fffff7fffff7fffffff7fffffdfdffdffff7ffffffffffffffdffffff7bffffbefff7ffffeefffeffffbffeffffffff6ffffdfffffffddfffffffffffdbffffffef7f7befffffffffffdbffffffffffbf6fffdcffffffff7ffff7adff7f3ffde7dfffff9fdf7fff6ff57ffffefaf7bffbfffffdeff5dfffffd7fd7afdffffbffffefbe7b6ffeffffbdf2ffefffbfdffef7ff5ffffffffffdff7f7ffffff77dffbdfffefefffff7dffd5ffffdfffbfe5ff7fddebfebcfbffdeffffaf597fffff5feeff795affbdf3db1c34ffffbedf6fde59f7ffde79b5ff7ff737fcffff9f3adffef5fbe77c5f65f1ff7fdfff77ff9f3dfdff3cdffffcd0fddf9bfffe777bdd9f9ff3bfdcb9bfdbf7b3f93cf166ee7dff951bb7e7de4d77d6fc79e795f2f26f7f4dafaa14727c7ddedd6fedf1df7d5775ddfde7f37da9a6d9f1bbfa75f7cf5ffe6ffbf3b7edffdbefb9f87fff36cfffbefdf2d65f0d5f76e9cfdbce35ed7ed3c7cf9fc7c63e7877de75f79d3ca17f8bfde9c73f7547af33af8f3cf1d7971d36cf34d34bbc7f7587d841478e6c96ae083164fc6e08dc32d58584c835ae4ad7e9204ccaa66833db5598526ec6e1034cd574f25928441f8301db29a2a7091e0a267241c8dc78505c5b024 2872 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH119 : Grid := ⟨9, 1402, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 583, 605, 649, 682, 759, 781, 869, 880, 913, 979]), [(9, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (3, (.dup 120 (.both (.dup 40 .one) (.add 400 .one)))), (1, (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.dup 54 .one)))) (.add 9 (.both (.dup 45 (.dup 297 .one)) (.add 234 (.both (.dup 252 (.dup 756 .one)) (.add 378 (.dup 90 .one)))))))), (8, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.dup 165 .one)))), (0, (.both (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.dup 70 .one)))) (.add 56 (.both (.dup 315 (.both (.dup 63 (.add 126 .one)) .one)) (.add 21 (.both (.dup 84 .one) (.add 252 .one)))))) (.add 749 (.both (.dup 252 .one) (.add 378 .one))))), (4, (.both (.both (.dup 9 (.both (.dup 27 .one) (.add 54 .one))) (.add 81 (.both (.dup 36 (.dup 54 .one)) (.add 162 (.both (.dup 45 (.add 63 .one)) .one))))) (.add 495 (.both (.both (.dup 90 (.add 126 .one)) .one) (.add 504 .one)))))], addDigits 0x30ba492096013092d87012480632432492406136084c328b4002c26d149a05209b08621963408b5d82135924317861d7cd2c063bfd921a0ca67bc1bed120968f4f345965a0c7ecbfd94586bc6db6fa09349b6b0ff7cd26d6a974bbddf6b749f7b6fb1fdad92ff7da4df6fb4fb7d34db75b4d9efbfda6eb69d7d77dbefb69ffdbedf4df6d2fde7dfcfbc9f77e7df6fbef2efeefffffebb5f77ffffaff2cdfdbfffbfb7fb7cfbffffffdffdfffbff7efd6dbfcffffffbf5efffdafffebfb5effffffffde6ffff7ffef7fcbdbfffffaffdbff7fffffefbf7fbff7dfdffefffffddfffefebffbffbfdff7fffffdfffffffedfefbfffffb7fffffeffffeff7fffffbffffff7ffefffffddf6f7ffffbfaffffffffffffbbffffdfffffffeffefffdfffbfefefffffffbefbefbfff7f7efdfff7ffffffffffffffffffffaf9ffffffeff7fbffffffffffffdbffffffeffffffffffffffbffffffffffffffeffffffffffffffffffffffffffffffffffffffbffffbbfffefffffdfffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffbffffffffffffeffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbfffffbfffeffffbffffffffffffffffffdfffffffffffffffffffffefffffffeffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7fffffffbfffeffffffffffffffdffffffffffffffffffdffffffffffff7ffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffff7ffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffefffffffffffffffffefffffffffffffffffefffffffffffffbfffefffffffffffffbfffefffffffffffffbffffffffffffefffffffffffffffdfffffffffffffdfffffcffffbffffffffffffffffffeffffffffffffffffffffffff7ffffffffffffffffffffffffffffeffffffffffffffffffffffbfffefffffffffffffff7ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffefffffffffffffbfffeffffbf7ffffffffff7dbffffffffffffffdffffffffffffffffbfffffffffffffffbffffffffffffffbffffffffffffeffffffffeffefbfffffffdfffffffefbfdfffffffffefffffbfffffff7ff5ffffffffffeffffffffeff7fbffffffffffffefffffffffffffffdfffffffeffefffffffff7fdfffffffffffefffffffbfffffffffffffffffff7df7fffffffefffdffffeff7fffffeffffffffffffffefffffffbf77ffffeffffeffffffffefffebffdefffffffffffffbffffffdfffdfffdfffffffffbffe7fefffdbfffffffffeff7fff7efffffbffb7f5ff9ffbfffdfb7dbeff7ffffffffeffffffefe7fffffdf7ffffdffffffffffffeff757ffdffff7beff7ff1fbefffebfd3effefbb5fe7b6fff5bfdfaf9feffddffb7fbfffefbbffeedd7fdfff7fffbffbebf47dffbecfeff7cffdffeff73f6f7afffdfbf77fbd5f9fcfbf5f7dff6ffd7f6f6ffec5fff6fdffdffb7fbfffef5f7777be6bf7f5ffff947fb67ffdbf717beffc7d7fdf6df79f77fcdfefd7dfedfef3fd26d47fbdfe5f0fbd6deafe6f7fffede7a65ffdf67b7ffffdf7ffed7fb1fd3fdffc7ffb7ffbdf7f77fffffefffdbfde6bef77d5fffb4fee9edfb7f7e976f7e97bdf2f37dbefd4f375f6ff6ffc9eec87f3c3eede6e7edeed5652f9ce9d79179def95f269f4966eb7de4d85fed194f63b3e9e4dae366d6ce4f17c9b79a6777a2bbc2f67dc4d4ed141d4dff8a2b3c945ee6db98fbc2f9bc8d7e351a6de6f37d56b0fb1f549924e673f7fc6c76df4b6cd3717e8394a5bb5d44a34128854cf59c0dcfca71e2d64fadd92df58ae9b9d7632357b5464be586dd7e3630881563697a92403d11b8054809a0fc58361629b20ae57c406a769e43141371069a6827884957fc08e4be74041a5da5f23034944c30130862c051ad1c5806bc49065669e4a54105134821a001 3144 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH126 : Grid := ⟨8, 1570, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869]), [(2, (.both (.both (.dup 96 .one) (.add 144 .one)) (.add 576 (.dup 240 .one)))), (8, (.both (.dup 99 (.both (.dup 297 .one) (.add 594 .one))) (.add 891 (.dup 396 .one)))), (7, (.both (.both (.dup 154 (.both (.dup 77 .one) (.add 385 (.dup 308 .one)))) (.add 308 .one)) (.add 1078 (.dup 77 .one)))), (4, (.both (.both (.dup 150 (.dup 25 .one)) (.add 75 .one)) (.add 325 (.both (.dup 50 .one) (.add 350 (.dup 100 .one)))))), (5, (.both (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.both (.dup 54 .one) (.add 162 .one))))) (.add 9 (.dup 45 (.dup 297 .one)))) (.add 495 (.both (.dup 90 (.add 126 .one)) .one))) (.add 999 (.dup 252 .one)))), (0, (.both (.both (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.both (.dup 28 .one) (.add 70 (.dup 98 .one)))))) (.add 28 (.both (.dup 28 (.both (.dup 105 .one) (.add 217 .one))) (.add 70 (.both (.dup 21 (.add 210 .one)) .one))))) (.add 413 (.both (.dup 42 (.add 210 .one)) (.both (.dup 56 (.add 84 .one)) .one)))) (.add 833 (.both (.dup 168 .one) (.add 280 .one)))))], addDigits 0x272febf9b7fe45eef5b75c4f7de5d3d657bf68c78baf7c9effd95ef6fddb4badffbb88fbf5bffa9efffde8e7b7cf7fdef3e9ce5bbf4b7bbff77d9cf0ffbe77fdffba9eeefffffb98fff9de6ff96efb97fffcefdbbffffbbffffffdf7fbd7f7bdee7fd6f7fbffffffff3d77fbfbff77fff3f7fef7fafeffff2ffe2ffd7ffffffbfdbeff7fffaffafeffdfff7ffffbffbfff7eefaeff5d7fffff9ffbff7dfbf3fbfbffffb77fffffffffdff7fffe3ffffffefffbfbfffffffffbfdffeffffff7fffad6ffffd36fffffffdc7fffffffffbfffffffdfffbfffdfffffedfffdfffffffdeffffffffff7ffffdffffef7fff7fffffeffffbffefefffff7faffffbfffffdeffffffffdffffdcff7bdafffeffbffffffffebffbfbffffffdeffdfffffff7ffffffefffffffffffffdfffffbffffffffffbf3ffafffffffbfffffffdfffffffffffffffffffffffffdfefffffffffdffffffbfbfffeeffffdffbfffffbd7fffffffb7ffffdfffffffff7ffffdffffffffffffddfffffff7ff7ffffffbfffffffffffffffffffffeffffdbfffdfffefff7bff9ffffbfffffffffffffffff7ffffefffffffffff3ffffffdeffffffbffffffffe7fff7ff7fffffffffffffffffffffffffffffffffffdf7ff7ffffffffffffffffffffbfffffffffffffbffffffffffffffffffffffffffffffffffffff7ffffffffffffffff7fffffffdfffffffffeffffffffffffeffffff7fffffffffbffffffffffffffffffffbfffffffffefffff7bffffffffffbfbeffefcfffffffffffffffffffbffffffffffffffffbffffffffffbf3fffffffffffffffffffffffddffffffffffffffffff7ffffffffffff7ffffffffffefeff8fffffffbfffbffffeffbfff77ffffffbffffffffffffffeffbfbfff7feeffffffffdbfffffe77fffff9fdfffedfffffefefffffffbfdffffffffff7fffffffefeeffffffffdff7ffffffafffff7fffbfffffeeffffffff77ecffeffdefffff7ffdffbffff7f7bffff96fffbfdfffdefffaffff7bffdfff7fbdff7fffffefffdffeffaefbfeffdfdffbffffffffffbffeffdfdf77bfdfdbeefbfffffb7f7ffddbffff6fb7fffcfbffffff7bffefffdffeff73fffdff9ffbefbe3fdffffbefeedbffbd6fdf76ffeffdfa4efffafffff9bbfefbff9fffdfdff8ef7f599e7effffb7df2faebefcffe7cfb7ce3daeff7fffdfb5cbdfeff7eb6ebf7fe7f6bb2fefffbff7ffd97fffbffe7bffef7eddffbbff7bb7ffffcddf2fff6a7fffffddeeeeff6cdffffdf7d7baf72fdd8ffffffbb7d4c5d6afbfbfbfc53ebafafff67dfee5f5f472fcd3dbaef76fddd7dd1ffbffbffbf3fdf7fd7ef9ffefbfccfd7aa7abf6ffc9f4df6ffa77cb9e9824 6832 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH122 : Grid := ⟨9, 1475, 4, (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), [(9, (.both (.dup 715 (.both (.dup 143 .one) (.add 286 (.dup 286 .one)))) (.add 1144 .one))), (7, (.both (.dup 198 (.both (.dup 33 .one) (.add 99 .one))) (.add 132 .one))), (8, (.both (.dup 55 (.both (.dup 22 (.dup 11 .one)) (.add 44 (.both (.dup 110 (.dup 220 .one)) (.add 121 .one))))) (.add 121 (.both (.both (.dup 110 (.add 22 (.both (.dup 44 .one) (.add 198 .one)))) (.dup 418 .one)) (.add 748 .one))))), (0, (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 .one)))) (.both (.dup 105 (.dup 210 .one)) (.add 255 (.dup 120 .one)))))) (.add 555 (.dup 160 .one)))), (1, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 6 (.both (.dup 7 (.add 18 .one)) .one)))) (.add 7 (.both (.dup 20 (.add 12 (.both (.dup 30 .one) (.add 60 .one)))) (.both (.dup 2 (.add 6 .one)) (.both (.dup 48 .one) (.add 104 .one)))))) (.add 139 (.both (.dup 15 (.add 20 .one)) (.both (.dup 24 (.add 60 .one)) .one)))) (.add 349 (.dup 50 .one)))), (4, (.both (.both (.both (.dup 3 (.both (.dup 1 .one) (.add 6 (.both (.dup 7 (.add 18 .one)) .one)))) (.add 7 (.both (.dup 20 (.add 12 (.both (.dup 30 .one) (.add 60 .one)))) (.both (.dup 2 (.add 6 .one)) (.both (.dup 48 .one) (.add 104 .one)))))) (.add 139 (.both (.dup 15 (.add 20 .one)) (.both (.dup 24 (.add 60 .one)) .one)))) (.add 279 (.dup 70 .one))))], subDigits 0x890c65d0d76bd4e4a91da6d35bb5deebbcfbff7ddff5ecffffffffff7fbfefeffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 18272 0x8000000000000000000000001000000000000000000000000010000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080020102000020000002802010004000002520800120000420220102100080212a40420216060000010172440080322204000001a3000200818702c060a001280340001602020001010100280283000082302862203026341a0a0410090423040232012010062300080b21948044008040001140214660000120020020072200c00a0000000000100003400004202000000250000100ea0046a0943021222200530400020428014042240a0275022c82531090e5828050614160021229822302670b04035221a0194710f22521e54bb3b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL110 : Grid := ⟨7, 1256, 0, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 287, 314, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214]), [(3, (.dup 350 (.both (.dup 175 .one) (.add 875 .one)))), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (7, (.both (.both (.both (.dup 24 (.both (.dup 12 (.add 3 (.both (.dup 2 .one) (.add 8 (.dup 48 .one))))) (.both (.dup 80 (.both (.dup 119 .one) (.add 255 .one))) (.add 2 (.both (.dup 5 .one) (.add 18 (.both (.dup 35 .one) (.add 105 (.both (.dup 42 .one) (.add 174 .one)))))))))) (.add 1 (.both (.dup 5 (.both (.dup 3 .one) (.add 7 (.both (.dup 6 .one) (.add 61 (.both (.dup 40 (.add 65 .one)) (.both (.dup 85 (.add 245 .one)) .one))))))) (.add 33 (.both (.dup 162 (.add 19 (.both (.dup 9 .one) (.add 36 (.both (.dup 18 .one) (.add 198 .one)))))) (.both (.dup 320 (.add 29 (.both (.dup 16 (.add 48 .one)) (.dup 96 .one)))) (.both (.dup 15 .one) (.add 65 (.both (.dup 48 (.add 62 .one)) (.dup 250 .one)))))))))) (.add 524 (.both (.dup 35 (.dup 115 .one)) (.add 75 (.both (.dup 20 (.add 100 .one)) (.dup 30 .one)))))) (.add 799 (.both (.dup 96 (.dup 64 .one)) (.add 208 (.both (.dup 42 .one) (.add 112 (.dup 80 .one)))))))), (6, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.dup 30 .one))))) (.add 7 (.both (.dup 2 (.add 6 .one)) (.dup 12 .one)))) (.add 35 (.both (.dup 6 (.both (.dup 2 (.add 12 .one)) (.both (.dup 9 (.add 39 .one)) (.both (.dup 28 .one) (.add 84 .one))))) (.add 4 (.both (.dup 12 (.add 20 (.both (.dup 4 (.add 36 .one)) .one))) (.both (.dup 5 .one) (.add 23 (.both (.dup 17 .one) (.add 42 .one))))))))) (.add 127 (.both (.both (.dup 40 (.both (.dup 5 (.add 7 .one)) (.both (.dup 24 (.add 88 .one)) (.dup 32 .one)))) (.add 16 (.both (.dup 18 (.both (.dup 48 .one) (.add 108 .one))) (.add 6 (.both (.dup 1 (.add 74 .one)) (.both (.dup 12 (.add 138 .one)) (.both (.dup 39 .one) (.add 165 .one)))))))) (.add 192 (.both (.dup 96 (.add 4 (.both (.dup 12 .one) (.add 60 (.dup 288 .one))))) (.both (.dup 200 (.add 40 (.both (.dup 88 .one) (.add 340 .one)))) (.both (.dup 108 (.add 247 (.dup 189 .one))) (.both (.dup 5 (.add 80 .one)) (.both (.dup 21 (.add 184 .one)) (.both (.dup 28 (.add 30 .one)) .one)))))))))))], addDigits 0xa32a222a6280000000000000000000021000010904000840990c21008410802809408080000900001000000000000000020004090000009101000000800000000100000810900000080200040000080900001100000800100900000900400020010900000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000008400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000f004841c4d4086ce1d10c80cdc058dc6f84490cb6c02890d19c66418e834826114104864d2812c02ffec906524d0c81496694e96182c96eb04846d6cc241c49ad964c2c12918c004d2cb0c9a49bcf3496e48cf34825f2c16e8ac03c9340259e0d0492407cb569a5da5935ca4000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000080000000000080200000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000008000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000040000000000000000000040000001010100000400000008000000400000000000011c0100a440a004d8440000000009000480000000000001000010000400010000010000400000000080002000000080000040000201000009000000000000000000000000000000000000000000000000200000000000000000000000000001000000000400000010000000080400000000090420000013200000001000010000000000000000000040000000000000000001002000002000000080000000400200000008000001000000000002000200400000240200000000000000000400200040001089640400081001011050000000012240040040491c0360a440e9044044004000100000104000200048004101244a4020c008000104809004000104100328b0ca20a2ca28b28348820a0ca2ca20a409a32a222a628a0620826822026422806ab2824d0fc64a2bffdfffffffffffa2280940808100090040100001200100097ffff3feff7fbf5ffb1fbbfd2cdf1002401180248c30dc000109825a4410c04109090091880c88811559fa289ffa69a27a69bf8348805a04a2d260a41900004040040a46208268220264629068a2935c46c26f73bf66f39eff7bee3ad2f6b76b7efee6a7bfebffbffdbffbffbff4e37a965bb7166a369bffbe7ffff6ffeabffed7ef6fffbef7d9fffbdbbfb7f6fffaeeefbff7feeff6feffd6ffbfff5ffef6bfbffdbefffff6fffffefffffffffffdfffdffbfffffdbddffffffffffffffffffffffffffffef77dffffffffffffffffffffffffedfffffffffb7fb7dbfffffb6fbefffffffffefffffef7fffffffb7fffffeffa5bfff3fbefffeff7f7ffbfffefbef7dd74f35df5d35d74d7cb77df5f35d35df50f6149459419511580c7117103d8341101504711070110554000000000000005dd7f6bf7f7efff6ffbfeffffedfeefff6800000000000000000000002c000effdbfee7fda73cf23fffef67da5bbef3fb6f6f6ff6e77f3777eea8605d74005965d0596407cb77da5f35d259f5be65cd59d959975b9df7d97ddfd9b9d6f914d6ca2b039908 672 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL127 : Grid := ⟨6, 1463, 0, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 104, 119, 127, 134, 159, 174, 179, 188, 209, 215, 223, 224, 239, 251, 255, 269, 299, 335, 349, 399, 431, 447, 449, 511, 524, 629, 674, 699, 767, 944, 959, 1007, 1023, 1119, 1199, 1343, 1349, 1399]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.dup 624 (.add 5 (.both (.dup 18 .one) (.add 378 .one)))) (.both (.both (.dup 2 (.both (.dup 1 .one) (.add 39 .one))) (.add 14 (.both (.dup 12 .one) (.add 65 .one)))) (.add 671 (.both (.dup 32 (.add 192 (.dup 256 .one))) (.both (.dup 28 .one) (.add 273 (.both (.dup 30 (.add 105 .one)) (.dup 189 .one))))))))), (2, (.both (.both (.both (.dup 66 (.both (.dup 11 (.both (.dup 22 .one) (.add 143 .one))) (.add 55 (.dup 132 .one)))) (.add 44 (.dup 121 .one))) (.add 264 (.both (.dup 22 (.both (.dup 33 .one) (.add 165 (.both (.dup 66 (.add 88 .one)) (.dup 330 .one))))) (.add 77 (.dup 308 (.both (.dup 11 (.add 33 .one)) .one)))))) (.add 1089 (.both (.dup 88 .one) (.add 220 .one))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.both (.dup 10 (.add 14 .one)) .one))) .one))) (.add 44 (.both (.dup 16 (.add 3 (.both (.dup 32 (.dup 64 .one)) (.add 6 (.both (.dup 2 .one) (.add 30 .one)))))) (.both (.dup 45 (.both (.dup 3 (.add 15 .one)) (.both (.dup 6 (.add 30 .one)) .one))) (.add 5 (.both (.dup 5 (.add 85 .one)) .one)))))) (.add 161 (.both (.both (.dup 24 (.add 6 (.both (.dup 16 (.add 32 .one)) (.both (.dup 36 (.add 132 .one)) (.dup 88 .one))))) (.both (.dup 27 (.both (.dup 18 (.add 63 .one)) (.dup 216 .one))) (.add 13 (.both (.dup 140 (.both (.dup 5 .one) (.add 35 .one))) (.add 225 .one))))) (.add 258 (.both (.dup 480 (.both (.dup 40 (.add 180 .one)) (.both (.dup 60 .one) (.add 444 .one)))) (.add 12 (.both (.dup 16 (.dup 128 .one)) (.add 18 (.both (.dup 27 (.add 198 (.dup 297 .one))) (.both (.dup 250 (.dup 350 .one)) (.add 54 (.both (.dup 8 .one) (.add 21 (.both (.dup 42 .one) (.add 231 .one))))))))))))))))], subDigits 0x1 7560 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH117 : Grid := ⟨12, 1295, 0, (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), [(10, (.both (.both (.dup 165 .one) (.add 495 .one)) (.add 1155 .one))), (12, (.both (.dup 429 (.both (.dup 143 .one) (.add 286 .one))) (.add 1001 .one))), (1, (.both (.dup 198 (.add 33 (.dup 66 .one))) (.dup 495 (.dup 132 .one)))), (0, (.both (.dup 110 (.both (.dup 55 .one) (.add 275 .one))) (.add 440 (.dup 165 .one)))), (7, (.both (.both (.both (.dup 8 (.both (.dup 6 .one) (.add 30 .one))) (.add 2 (.both (.dup 16 (.dup 60 .one)) (.add 1 (.both (.dup 32 (.add 123 .one)) .one))))) (.add 254 .one)) (.add 510 (.both (.dup 128 .one) (.add 768 .one))))), (4, (.both (.both (.both (.dup 2 (.dup 6 .one)) (.add 3 (.both (.dup 4 (.add 11 .one)) .one))) (.add 30 (.both (.dup 32 (.dup 96 .one)) (.add 8 (.both (.dup 40 .one) (.add 216 .one)))))) (.add 510 (.dup 128 .one))))], addDigits 0x320700241003927068a49c310550ca10c018650a69a4b20270201c508b772e89c9b39640e895cb38754c2494318430c219438a332ec9eda292f0c61c5181754c659c208714404dc128774265f53c177096194380554eadd89285f4a65183b2712fa9f5bb15446ed9c8b0550a698cb30730661651bb6526a9c4b28460fa988928010ea85d8392f07c8c4bfa6926a1c529b5e6ac5fd299670de0410015d0de1880ba012ca00c328340ce14d091764d659c1104408419c1281300e1dd339250e218c3d25f6cc55d179560ee9dcb286700e014118750e019c388730b49dcb384f0cc19c0307f4c45b4358690c616938b7f2da1f0338714c64d83d0754565dc3587644251c1b8774425fd0d97d4f65bc170774c65793797604a1bc398610c614c358754d65dd1f9670e89d59396f0841dc038714a05f53db776de53c1e87e0fa8d8928374c64f11fb0e2fe1bc38a7465a53c3f05c4ec5d519b7f61c5f5179360be969b392507a9f8bfa542ce13c1f04a08e1b8178660da08c2d8470661ac3d8670dc1fd171470ca1481386604613c3b8020c413c3f87f4fedfd9694c0ee13c3b0670361ec3106f0fc1dc3ba566ca57c3f8760ee96dbb9774fe5f43fa772fe0f93bb766fed7cbe87f0fe1f41d86b0da1dd33947076190368734365553db6f2de1ed1f97d4fecdcb786704611c3b8730769d5bf17f47edfdafb7d27e1ec3f87508e14d399670de0cdbbb7e6fed5d969670f0974ba87d06611c370794beddc9fa7f2081ed1995f07c1f51995c4de45d0f35c6de45035841044178398600669f48f25d63c4b80a0730501b41d87f47651c3b25f6ac55d159540fe1d83d84e0be0c43186b06417c2fa5f22c9f1b397e0761d81f0714725fc3706703e1ec3d85a0da1583983e0ce1c5399754f645c2f8574465983fa7127a1fd2d1774565fd1517f49e57d1297d0721493195d4d657c3d8260d615d3d95c476c94be86b0e414409a3762c57d3bb7f69c57d1b96d05a1fc0b85e4f64543fa176cc5713f91f0fe9b8928290ee1141b25760e57d0b1774185941b87b4da5552f9174d65f5379544fcc78bf84a0fa1e43da692de0dc3087a0bc99c9f06b0941c81487f05602c278514865f9361174865f81785e0621c01f8780e49d49784f09c1dc3fa6520e138118740c616c198534ae5941785b4e65d8368170e61f03b8300e61dd1791509a1781d2662881641e8770261c41986a03c9dd9395c46c518168400e20743d8530c21e9359070be8b0a28060d21e0148410060cc218690141bc25070444510108290c6120158100560081180a094 5760 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL123 : Grid := ⟨5, 1453, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 187, 220, 286, 297, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221, 1309]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (2, (.both (.dup 88 (.both (.dup 176 (.add 33 (.both (.dup 44 .one) (.add 396 .one)))) (.both (.dup 11 (.dup 55 .one)) (.add 286 (.dup 165 .one))))) (.add 22 (.both (.dup 165 (.both (.dup 99 (.add 198 .one)) .one)) (.add 22 (.dup 220 .one)))))), (3, (.both (.both (.dup 6 (.both (.dup 3 (.both (.dup 5 .one) (.add 17 .one))) (.add 1 (.both (.dup 4 (.add 48 .one)) (.both (.dup 9 (.add 73 .one)) (.both (.dup 22 (.add 40 .one)) .one)))))) (.add 4 (.both (.dup 80 (.add 11 (.both (.dup 4 (.dup 12 .one)) (.add 24 .one)))) (.both (.dup 33 (.add 25 (.dup 42 .one))) (.both (.dup 10 (.add 30 .one)) .one))))) (.add 125 (.both (.both (.dup 18 (.both (.dup 27 (.add 99 .one)) (.both (.dup 30 (.add 36 .one)) .one))) (.add 2 (.both (.dup 35 (.add 12 (.both (.dup 49 .one) (.add 140 .one)))) (.both (.dup 72 (.dup 88 .one)) (.add 22 (.dup 10 .one)))))) (.add 198 (.both (.dup 144 (.add 12 (.both (.dup 24 .one) (.add 420 .one)))) (.both (.dup 160 (.add 76 (.both (.dup 240 .one) (.add 720 .one)))) (.both (.dup 6 (.add 54 .one)) (.both (.dup 13 (.add 188 .one)) (.both (.dup 26 .one) (.add 126 (.both (.dup 99 (.add 126 .one)) (.dup 446 .one))))))))))))), (5, (.both (.both (.both (.dup 3 (.both (.dup 6 (.both (.dup 5 .one) (.add 17 .one))) (.add 1 .one))) (.add 7 (.both (.dup 4 (.add 8 .one)) .one))) (.add 27 (.both (.dup 12 (.both (.dup 2 .one) (.add 20 (.both (.dup 9 (.add 15 .one)) .one)))) (.add 4 (.both (.dup 6 (.add 18 (.dup 14 .one))) (.both (.dup 3 .one) (.add 13 (.dup 45 .one)))))))) (.add 95 (.both (.both (.dup 12 (.both (.dup 4 .one) (.add 32 (.dup 52 .one)))) (.add 9 (.both (.dup 6 (.add 15 (.dup 24 .one))) (.both (.dup 10 (.add 95 .one)) (.both (.dup 29 (.add 55 .one)) .one))))) (.add 120 (.both (.dup 64 (.both (.dup 8 .one) (.add 120 .one))) (.add 9 (.both (.dup 30 (.add 15 (.dup 80 .one))) (.both (.dup 18 (.add 135 .one)) (.both (.dup 21 (.add 279 .one)) (.both (.dup 90 .one) (.add 223 (.dup 192 .one)))))))))))))], addDigits 0x202000002204400000000410a410c0800202810402096482b4061ad108cb492288212eb1d2b0d64a68114b24152431140044504000010000000000000000000000000000a000200600000800200000a0100080100204020020060000aa0002c0192820202a80c0221648a000088510ac30d6088052ab0c030964ae95861ad108cb496a88650eb1 14040 0x40000000000000000000000000000000040000000000400000000000000000000040080000200400801002000000010020000080100200400801002000008010020040080100200400800002004008010000040080100200000801002000008000020000000000000000801002000000010020040080100000400800002004008010020040080100000000801002004000010020000080100000400040002004008010020040080100200400800002004008010020040080100200400801002004008010020000080100200000801000004008010020040080100200400801004d8db4b690929acb5b6b296d08a53632d4d8581b6924002901b0a406d2100009414c810024060090934a2049688984a2b2928a9b5b6a6d6dadb536b6d6dadb596b6d6dad15b68690dadb536b4d6dad15a6b656cac95b696d4d29b5b614d6d81b42024d4d85353694c0825b5b63286d018520b656885053686409012030a406d21012016508a10482104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104208410821042084108210420841082104222404809252424148090561ac558e90522248584925a6ac2780f19e12cc78ab29a234f79cb31e62c6490d3161344792d056434449091120a404809052424048290120a016809212624048890124240680901a0341694921262464809292424c498b212624a49c921262ca49092d652cc79cf2da434a79e931a62ce598f39e52cc798f29a634e7982104308410821042084108210420841082106608410831442084108210430c43082104608410821042084108210420841082104208410821042884108210420841082104208510821042084108210420841082104208410821042084108210420c510821042084108310420841082104208410821042084108210420841082104208410821042941282504a4941282504a0841282104a0941282104a09410825042084128250c24949082104a0941082504a084128250ca0941286504a09432a6d04a194168254ca4b49286545a4943382504e994169270ce5b4969614de595b0a2f2d65bdb3b674ded9db5b636ded9d35b6f6d29ad338630d25bcb58616ce59d31a670c61ad338670d659cb186300600c0184300600c01802006008018030060080180300000c0100200600c010430040080180300400c0180200600c0180300600c018030060040180300600c0180300600c0084300600c0180300600c018030060080180308400c0100300600c008030040080180300400c01002006008010030040080180308400c0100200600c01003004000140280504a0141280504a0141280504a0140080504a0840280500a0140282100a0140280500a0140280500a0140280504a0140280500a0340280d00a0140282500a0140280500a0140280500a0140280500a0141280500a0140280d00a0140680100a0140280500a0040680504a0140280500a0140280501a0140280500a0340280500a0140687defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdf7bef7defbdd5beb7d6dadb5beb7d6fa9e53aa716fadd5b6a796da5953c87d0e21e5328754d25d4b08614ca19538b6d2ca9e4ba86d2fa9b4bab7d6eadf5beb7d6fadf5beb7d6fadf5be97d6dad95beb756fadf5be97d6fa5f4be9796dadd5b8b7d6d2df5b2b654fadd5b4b716dad9534b7d6f29e5328710f25f4b48716ca59530a650e21e5328750d2594b0865ceb9c73ae75ceb9d73ae75ceb9d73ae75ceb9973ae75ceb9d73ae75ceb9c73ac75ceb9973ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75eeb9d7bae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d73ae75ceb9d7bae75cebdd73ae75ceb9d73ae75cebdd73ae75ceb9d73ae75ceb9d73af75c6b9d73ae75eeb9d73ae75cebdd4bad75ae9192bac75aeb196328650eb1d4ba565ae915032d45a8a516b21450c1514a20442c8510b2974aa8596aa9048a3192aa970aea5d618d5126b1c2ba9358a359436c11aa8590b8c752eb142ba90586310482800a20080809550400800000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL120 : Grid := ⟨8, 1008, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979]), [(2, (.dup 512 .one)), (8, (.both (.dup 572 (.add 143 (.both (.dup 143 .one) (.add 286 .one)))) .one)), (6, (.both (.dup 88 (.both (.dup 11 (.dup 55 .one)) (.add 33 (.both (.dup 44 (.dup 176 .one)) (.add 253 .one))))) (.add 22 (.both (.dup 165 (.both (.dup 44 (.add 198 .one)) .one)) (.add 22 .one))))), (0, (.both (.dup 24 (.both (.both (.dup 48 (.add 7 (.both (.dup 4 .one) (.add 16 (.dup 96 .one))))) (.both (.dup 2 (.dup 3 .one)) (.add 15 (.both (.dup 5 .one) (.add 110 (.both (.dup 56 (.add 74 .one)) .one)))))) (.add 335 .one))) (.add 1 (.both (.both (.dup 90 (.add 8 (.both (.dup 3 (.add 5 .one)) (.both (.dup 20 (.add 40 .one)) (.dup 80 .one))))) (.both (.dup 121 (.add 5 (.both (.dup 7 .one) (.add 47 .one)))) (.both (.dup 3 .one) (.add 33 (.both (.dup 28 .one) (.add 77 (.dup 77 .one))))))) (.add 208 (.both (.dup 160 (.add 110 (.both (.dup 28 (.add 192 .one)) (.both (.dup 80 .one) (.add 320 .one))))) (.both (.dup 210 (.both (.dup 105 .one) (.add 420 .one))) (.add 42 (.both (.dup 18 .one) (.add 126 (.both (.dup 45 (.add 297 .one)) (.both (.dup 70 .one) (.add 198 (.dup 320 .one)))))))))))))), (5, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.both (.dup 5 .one) (.add 15 .one))))) (.add 11 (.both (.dup 2 (.add 4 .one)) (.dup 9 .one)))) (.add 26 (.both (.dup 3 (.both (.dup 5 .one) (.add 18 (.both (.dup 12 (.add 15 .one)) .one)))) (.add 1 (.both (.dup 14 (.add 8 (.both (.dup 4 .one) (.add 20 .one)))) (.dup 52 .one)))))) (.add 80 (.both (.both (.dup 15 (.both (.dup 9 .one) (.add 39 (.dup 40 .one)))) (.add 3 (.both (.dup 28 (.both (.dup 16 .one) (.add 56 .one))) (.add 42 (.both (.dup 6 (.add 18 .one)) (.dup 63 .one)))))) (.add 111 (.both (.dup 80 (.add 8 (.both (.dup 56 .one) (.add 120 .one)))) (.both (.dup 60 (.dup 348 .one)) (.add 18 (.both (.dup 72 (.add 33 (.dup 135 .one))) (.both (.dup 14 .one) (.add 276 (.both (.dup 39 .one) (.add 162 .one)))))))))))))], addDigits 0x2008 11044 0x8000020000080000200801001002808008004068050100340280c0180100600d00a0300680d01a0300200901a0200200d00a034068080020340280001a0140000000002000000010000040080000000400000002002000010000000080000000400000002000000010000040080080000400000002000000000000000080080200600000002002000000000020000000000200000000000000000000000000080000200000801000000000010000000080000200001002004008010020040080100200400803002004008010020040080100200400801002004008010020040080100200200801002004008010020040080100200000800002004008000020040080000000400c0000200c00901002004008010020000090000200000001002004000010020000080200200590e31e03cc698b21a634c680931c2388598f31e43c4f88e01e63cc790b31063c0588f31603c8698a21e63c4510f23a2308580b31e02cc658f01a23cc700f3386300f98f31e0348e1af017628df90f31a63c8e98d31e036c718f21b62cc790b33c6bc0f92f33e474c698f01e6ecd780b03e6bc0f98f2736ce10f2186b0a692c1584bcb619e3ba5328610d31d2388f90c338434b61fc31e73ac654f29b6b0ee90ca1c774969ae27a53cae58f2b94f2979aeb784fefe1bc37e730ce10f25a6f2a794cab8634a612c21a6b0de10f258470c696c2d8434f61bc25e434ce58d2594f08794c3b943ca7d3cbde4328fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbfe7fcff9ff3fe7fcff9ffbfe7fcff9ff1fe7fcff1fd3ff7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcffdff3fe7fcff9ff3fc7fcff1ff3fc7fcff5fd3fb7f8ff1fd3fd7fcfe1fe3fb7f6ff1fc3f97f8fe1fc3fc7f0fe1fc3f87f0ff5fd3f97f4ff5fcbfc7f0fe1fdbfe7f0ff5ff3fb7f8fb80218c11c0306608c13ca305e00e31c638420cc128a19661ae118630cf38c71a2b04388c11c6104638e788a31ce39d51a6384718e57cf01c20ac70cf20f338c70ce11c73ce52ce21e40ac104721e338a50aa11c73c4508461e20c4700e0142388700291c838c508f21e43a4702e31c33983146b1c83c21ecf05e41e61c4734e11c831a39c73be41ec7d4e5af2584f35738c7394398719eb3fefc5f49f77c6f387b2ef7de714f39ee3ce79de79775eef3cfb97f7fc3bdffbfe3de7fdfd8f71d67387f35f3fa7dcf69cf3de5d5ff8c76dedf87f9ff7fe7bdffbff3fe7fdff9ff3fe7fcff9f73fe77cff1f73be7f9be11c3d8cf41f17d27a4f4dfb3c3785f89e00c2786d05617c2784709f13f2705f8d411e3f85f48f17c0786f89e1713725f8ff11c25c4f49e17d3784703613527a7d09e01837a5540415a274410301192505d49693c3f24e09e1792744e0bf1342505c0961142e20640c178244420fd1d02185009c06326c7fc279f53f6574fa9dd0b27987314b37e7fcab8a71fc13cfb1ff2927c0fb85314e6ec259353e453cdf8d22ba5947e14b0d469c251bc37e154521fe008710e204338c73c2696437616cd51e72967b4ff9453c877c2e9fe3ae564fc9ff2a2790fe84f2ec61ca69bc3fe16cf11bf0960b8d384f37c4bc061b427c03c171160144f88b80700807c07056342024b611500a6109480b04c09802034068010501090120000000200c0380208020010000100000000008000000200000004210c5318e018400180421046000001000210042008000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL122 : Grid := ⟨4, 1087, 3, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 62, 69, 80, 89, 95, 99, 111, 134, 139, 149, 159, 161, 174, 191, 209, 223, 224, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049]), [(4, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 22 (.dup 30 .one)) (.add 7 (.both (.dup 3 .one) (.add 135 .one))))))) (.add 8 (.both (.dup 15 (.both (.dup 12 .one) (.add 81 (.dup 30 .one)))) (.add 23 (.both (.dup 72 (.add 22 (.both (.dup 114 .one) (.add 324 .one)))) (.both (.dup 5 (.add 143 (.dup 225 .one))) (.both (.dup 32 (.dup 192 .one)) (.add 3 (.both (.dup 77 (.dup 208 .one)) (.add 115 (.dup 130 .one))))))))))) (.add 524 .one)) (.add 639 (.both (.both (.dup 60 .one) (.add 224 (.dup 96 .one))) (.add 332 (.both (.dup 30 (.add 78 .one)) (.dup 36 .one))))))), (0, (.both (.both (.dup 6 (.both (.dup 1 (.both (.dup 2 .one) (.add 13 .one))) (.add 5 (.both (.dup 36 (.dup 48 .one)) (.add 24 (.both (.dup 11 (.add 34 .one)) (.dup 20 .one))))))) (.add 4 (.both (.dup 13 (.both (.dup 5 (.add 22 .one)) .one)) (.add 11 (.both (.dup 3 (.add 9 .one)) (.both (.dup 17 (.add 47 .one)) (.dup 19 .one))))))) (.add 99 (.both (.both (.dup 80 (.add 12 (.both (.dup 8 .one) (.add 144 (.both (.dup 24 .one) (.add 64 (.dup 240 .one))))))) (.both (.dup 75 (.both (.dup 125 .one) (.add 350 (.dup 150 .one)))) (.add 26 (.both (.dup 34 (.both (.dup 2 .one) (.add 224 .one))) (.add 14 (.both (.dup 70 (.both (.dup 238 .one) (.add 490 .one))) (.add 49 (.both (.dup 99 (.dup 216 .one)) (.add 135 (.both (.dup 243 .one) (.add 486 .one))))))))))) (.add 908 .one))))), (1, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) .one))) (.add 34 (.both (.dup 6 (.add 1 (.both (.dup 2 (.add 12 .one)) (.both (.dup 11 (.add 28 .one)) (.both (.dup 30 (.add 54 .one)) .one))))) (.both (.dup 65 (.both (.dup 5 .one) (.add 28 .one))) (.add 10 (.both (.dup 27 .one) (.add 67 (.dup 32 .one)))))))) (.add 149 (.both (.both (.dup 24 (.add 50 (.both (.dup 16 .one) (.add 100 (.dup 60 .one))))) (.both (.dup 15 (.add 10 (.both (.dup 50 .one) (.add 245 .one)))) (.both (.dup 12 .one) (.add 39 (.both (.dup 14 (.add 67 .one)) (.both (.dup 22 (.add 189 .one)) (.both (.dup 62 (.add 99 .one)) .one))))))) (.add 282 (.both (.dup 360 (.add 18 (.both (.dup 36 (.add 54 .one)) (.dup 198 .one)))) (.both (.dup 32 (.add 16 (.dup 320 .one))) (.both (.dup 140 (.add 128 (.dup 196 .one))) (.both (.dup 10 (.add 198 .one)) (.both (.dup 33 (.add 135 .one)) (.both (.dup 93 .one) (.add 288 (.dup 225 .one)))))))))))))], subDigits 0x3ffffffb2000000000000001b7ffffffffffffffffffdfffffffffff9ffb6ff7ffffffff7fffdfffdfffffffffffffffffffffffffffffffffefffff8000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000100000000000000000020000000000000000000000000000003ffffffb2000000010002001b7ffffffffffffffffffdfffffffffff9ffb6ff7ffffffff7fffdfffdfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000004dffffffffffffffe4900000000000000000020002000000060049008000000008000200020100010000400000000402480180000001000108 3648 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000100020000100000000000000000000002000000000000000000000000000000000100010000400000000402480180000000000108000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL111 : Grid := ⟨13, 1406, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 479, 511, 524, 639]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (13, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (10, (.both (.dup 15 (.both (.dup 8 .one) (.add 134 .one))) (.add 1 (.both (.both (.dup 2 .one) (.add 28 (.dup 33 .one))) (.add 158 .one))))), (7, (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.both (.dup 3 (.add 15 .one)) (.both (.dup 5 .one) (.add 26 .one)))))) (.add 15 (.both (.dup 24 (.both (.dup 2 .one) (.add 5 .one))) (.add 16 (.dup 16 .one))))) (.add 49 (.both (.both (.dup 6 (.both (.dup 4 .one) (.add 14 (.dup 11 .one)))) (.add 13 (.both (.dup 4 (.add 17 .one)) (.both (.dup 9 .one) (.add 37 .one))))) (.add 55 (.both (.dup 45 (.both (.dup 9 (.add 30 .one)) .one)) (.add 23 (.both (.dup 32 (.dup 96 .one)) (.add 34 (.both (.dup 13 .one) (.add 38 .one))))))))))), (6, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.dup 5 .one)))) (.add 15 (.both (.dup 2 .one) (.add 5 (.dup 3 .one))))) (.add 24 (.both (.dup 2 (.both (.dup 3 .one) (.add 15 (.dup 14 .one)))) (.add 7 (.both (.dup 3 .one) (.add 13 (.both (.dup 5 (.add 25 .one)) (.both (.dup 6 (.add 39 .one)) (.dup 18 .one))))))))) (.add 104 (.both (.dup 3 .one) (.add 57 .one)))))], subDigits 0x1fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe 15908 0x1fffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL125 : Grid := ⟨3, 1205, 0, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 377, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1049, 1079, 1119, 1199]), [(2, (.both (.both (.dup 6 (.both (.dup 3 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 48 (.dup 160 .one)) (.add 34 (.dup 39 .one)))))) (.add 4 (.both (.dup 35 (.both (.dup 23 .one) (.add 135 (.both (.dup 175 .one) (.add 385 .one))))) (.add 9 (.both (.dup 29 (.add 2 (.both (.dup 9 .one) (.add 19 (.dup 125 .one))))) (.both (.dup 4 (.add 94 (.both (.dup 68 (.add 144 .one)) .one))) (.both (.dup 64 (.add 114 (.dup 256 .one))) (.both (.dup 5 (.add 13 .one)) (.both (.dup 26 (.add 86 .one)) (.both (.dup 63 (.add 490 .one)) (.dup 386 .one))))))))))) (.add 674 (.both (.dup 135 .one) (.add 221 (.dup 49 .one)))))), (0, (.both (.both (.both (.dup 4 (.both (.dup 2 (.dup 9 .one)) (.add 1 (.both (.dup 16 (.add 78 .one)) (.both (.dup 22 (.add 26 .one)) (.dup 250 .one)))))) (.add 3 (.both (.dup 14 (.both (.dup 35 (.add 171 .one)) (.dup 52 .one))) (.add 21 (.both (.dup 10 (.both (.dup 115 .one) (.add 245 .one))) (.add 15 (.both (.dup 15 (.add 8 (.dup 177 .one))) (.both (.dup 7 (.add 65 .one)) (.both (.dup 64 (.add 88 .one)) .one))))))))) (.add 319 (.both (.dup 240 (.both (.dup 32 (.add 80 .one)) (.dup 40 .one))) (.add 30 (.both (.dup 70 (.both (.dup 28 .one) (.add 280 .one))) (.add 130 (.both (.dup 8 (.add 24 .one)) (.both (.dup 45 .one) (.add 96 (.dup 99 .one)))))))))) (.add 755 (.both (.dup 240 (.add 12 (.both (.dup 72 .one) (.add 192 .one)))) (.both (.dup 32 (.add 108 (.dup 256 .one))) (.both (.dup 26 (.add 268 .one)) (.both (.dup 44 .one) (.add 144 (.dup 45 .one))))))))), (3, (.both (.both (.both (.dup 4 (.both (.dup 1 (.both (.dup 2 .one) (.add 19 .one))) (.add 9 (.both (.dup 24 (.add 2 (.dup 44 .one))) (.both (.dup 18 .one) (.add 40 .one)))))) (.add 8 (.both (.dup 6 (.both (.dup 22 (.add 33 .one)) .one)) (.add 18 (.both (.dup 3 .one) (.add 8 (.both (.dup 10 .one) (.add 28 (.dup 12 .one))))))))) (.add 95 (.both (.dup 4 (.both (.dup 12 .one) (.add 44 .one))) (.add 9 (.both (.dup 7 (.add 23 .one)) (.dup 15 .one)))))) (.add 149 (.both (.both (.dup 50 (.both (.dup 25 .one) (.add 120 (.both (.dup 30 .one) (.add 130 .one))))) (.add 10 (.both (.dup 224 (.both (.dup 24 (.add 96 .one)) (.dup 64 .one))) (.add 29 (.both (.dup 21 (.add 126 .one)) (.both (.dup 54 (.add 189 .one)) (.dup 99 .one))))))) (.add 362 (.both (.dup 160 (.both (.dup 20 (.add 28 .one)) (.both (.dup 128 .one) (.add 352 .one)))) (.add 13 (.both (.dup 45 (.add 105 (.dup 270 .one))) (.both (.dup 12 (.add 231 .one)) (.both (.dup 32 (.add 595 .one)) (.both (.dup 42 (.add 483 .one)) (.both (.dup 51 .one) (.add 315 (.dup 56 .one))))))))))))))], subDigits 0x4000000000000000000000000000000000000000000000000000000004000000800000000000000000004000000000000000000000000000000000010000000002aa00000000000000000005ffff000000000000000000000000000000000000440000000040000000000400000000000000000000000000000000000400000080000000000000000000401001000000000001000000000000000001000000000555fffffffffffffffffffa0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffff 3996 0x2aa00000000000000000005ffff000000000000000000000000000000000000040000000040000000000400000000000000000000000000000000000000000000000000000000000000001001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000400000000000000000000000000000000000000000000555fffffffffffffffffffa0001000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH123 : Grid := ⟨6, 1377, 2, (0, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567, 999, 1143]), [(0, (.both (.dup 128 (.dup 64 .one)) (.add 448 (.both (.dup 192 .one) (.add 640 .one))))), (4, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.both (.dup 54 .one) (.add 162 .one))))) (.add 9 (.dup 45 (.dup 297 .one)))) (.add 567 (.dup 432 .one)))), (2, (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 441 (.dup 112 .one)))), (6, (.both (.dup 33 (.both (.both (.dup 11 .one) (.add 22 .one)) (.add 66 .one))) (.add 682 (.both (.dup 462 (.dup 77 .one)) (.add 363 (.dup 264 .one)))))), (3, (.both (.both (.dup 16 (.add 1 (.both (.dup 8 (.add 6 (.dup 40 .one))) (.both (.dup 10 .one) (.add 94 (.dup 32 .one)))))) (.both (.dup 2 (.both (.dup 3 .one) (.add 6 .one))) (.add 13 (.both (.dup 21 (.add 7 (.dup 42 .one))) (.both (.dup 112 (.dup 210 .one)) (.add 22 .one)))))) (.add 575 (.both (.dup 96 .one) (.add 320 (.dup 112 .one)))))), (1, (.both (.both (.both (.dup 6 (.add 3 (.both (.dup 9 .one) (.add 18 (.dup 18 .one))))) (.dup 57 .one)) (.add 81 (.both (.dup 9 (.add 12 .one)) (.dup 36 .one)))) (.add 165 (.both (.dup 42 .one) (.add 72 .one)))))], addDigits 0x416db6d96db6d945b6db29b6db4db6db6db4db6db4db6db6db65b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db65b6db6db6d36db6db4db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6cb6da6db6da4934d16cb4d3482 668 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL108 : Grid := ⟨6, 1149, 0, (8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 693, 759, 781, 814, 869, 880, 913, 979, 1045]), [(3, (.both (.dup 512 .one) (.add 1024 .one))), (0, (.both (.both (.both (.dup 5 .one) (.add 34 (.both (.dup 28 .one) (.add 100 .one)))) (.add 404 (.dup 162 .one))) (.add 755 (.both (.dup 54 (.dup 324 .one)) (.add 84 (.both (.dup 96 (.add 24 (.dup 160 .one))) (.both (.dup 63 (.add 105 .one)) .one))))))), (5, (.both (.dup 5 (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 14 .one))) (.add 4 (.both (.dup 3 (.add 22 .one)) .one))) (.add 314 .one))) (.add 11 (.both (.both (.dup 45 (.add 6 (.both (.dup 42 .one) (.add 117 .one)))) (.both (.dup 17 (.add 16 (.dup 36 .one))) (.both (.dup 2 .one) (.add 116 (.both (.dup 54 (.add 61 .one)) .one))))) (.add 312 (.both (.dup 81 (.dup 162 .one)) (.add 216 .one))))))), (6, (.both (.both (.both (.dup 40 (.add 4 (.both (.dup 6 (.add 3 (.both (.dup 2 .one) (.add 16 .one)))) (.both (.dup 35 (.dup 95 .one)) (.add 15 (.both (.dup 15 .one) (.add 108 (.both (.dup 32 .one) (.add 112 .one))))))))) (.both (.dup 3 (.both (.dup 2 .one) (.add 8 (.both (.dup 6 .one) (.add 72 (.dup 108 .one)))))) (.add 1 (.both (.dup 98 (.add 5 (.both (.dup 21 .one) (.add 105 .one)))) (.both (.dup 5 (.add 25 .one)) (.both (.dup 32 (.add 222 .one)) (.both (.dup 61 .one) (.add 160 .one)))))))) (.add 319 (.both (.dup 28 (.add 30 (.dup 70 .one))) (.both (.dup 4 .one) (.add 16 (.both (.dup 5 (.add 64 .one)) (.dup 24 .one))))))) (.add 503 (.both (.both (.dup 48 (.add 8 (.both (.dup 72 (.add 88 .one)) .one))) (.both (.dup 25 (.add 171 .one)) (.both (.dup 63 .one) (.add 136 .one)))) (.add 252 (.both (.dup 240 (.add 12 (.both (.dup 30 (.add 42 .one)) .one))) (.both (.dup 12 (.add 204 .one)) (.both (.dup 44 .one) (.add 140 .one))))))))), (2, (.both (.both (.both (.dup 1 (.dup 4 .one)) (.add 2 (.dup 5 .one))) (.add 9 (.both (.dup 2 (.both (.dup 4 .one) (.add 8 .one))) (.add 5 .one)))) (.add 26 (.both (.both (.dup 2 (.add 3 (.dup 10 .one))) (.dup 8 .one)) (.add 18 (.both (.dup 3 (.dup 15 .one)) (.add 5 (.dup 6 .one))))))))], subDigits 0x200000000800000000000000000000000004 8632 0x10000000040000000000000000000000000000000000000000000000602800000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH127 : Grid := ⟨5, 1305, 3, (0, [0, 9, 27, 54, 63, 117, 135, 243, 279, 495, 567]), [(0, (.both (.dup 384 .one) (.add 576 .one))), (1, (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.dup 56 (.dup 210 .one)))) (.add 553 .one))), (5, (.both (.both (.dup 44 (.dup 22 (.both (.dup 11 .one) (.add 99 .one)))) (.add 88 (.both (.dup 55 (.add 66 .one)) (.dup 341 .one)))) (.add 649 (.both (.dup 220 (.both (.dup 44 .one) (.add 110 .one))) (.add 396 (.both (.dup 77 (.add 99 .one)) .one)))))), (3, (.both (.dup 36 (.both (.both (.dup 27 .one) (.add 81 (.dup 54 .one))) (.add 243 .one))) (.add 9 (.both (.dup 297 (.dup 45 .one)) (.add 486 (.dup 126 .one)))))), (4, (.both (.both (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 99 .one))) (.add 297 (.dup 132 .one)))) (.add 154 (.both (.dup 33 (.add 66 (.dup 121 .one))) (.both (.dup 55 .one) (.add 363 .one))))) (.add 605 (.both (.dup 44 .one) (.add 88 .one)))) (.add 869 (.both (.dup 44 .one) (.add 176 .one))))), (2, (.both (.both (.both (.dup 2 (.both (.dup 1 (.dup 5 .one)) (.add 11 (.dup 4 .one)))) (.add 20 (.both (.dup 3 .one) (.add 7 (.dup 4 .one))))) (.add 35 (.both (.dup 16 (.add 12 (.both (.dup 8 .one) (.add 48 (.dup 32 .one))))) (.both (.dup 42 (.add 6 (.dup 84 .one))) (.both (.dup 27 .one) (.add 156 (.both (.dup 32 .one) (.add 96 .one)))))))) (.add 383 (.both (.dup 64 .one) (.add 192 .one)))))], subDigits 0xd1e6ccdeb4fa49f7bdafffb67b67b7deb59f5dfd93db7ff3fdeff6ff6fbbffffbfd7eddedfbfffdffdfffffffdfbfdd7ffffffff7ff7ff7fffffffff8 9700 0x28080182104200c00803000004000600000000000000000020000000000000000000000001800002004010020000080100200506e4f8350e81d880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


-- Each decision is checked separately by the kernel.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem checkedGrids :
    (((((gridL119.ok = true ∧ gridL118.ok = true) ∧ (gridL116.ok = true ∧ gridL113.ok = true)) ∧ ((gridL112.ok = true ∧ gridL115.ok = true) ∧ (gridH115.ok = true ∧ (gridH110.ok = true ∧ gridH114.ok = true)))) ∧ (((gridH116.ok = true ∧ gridH120.ok = true) ∧ (gridL126.ok = true ∧ gridH111.ok = true)) ∧ ((gridL121.ok = true ∧ gridH113.ok = true) ∧ (gridH112.ok = true ∧ (gridL114.ok = true ∧ gridL117.ok = true))))) ∧ ((((gridH125.ok = true ∧ gridH108.ok = true) ∧ (gridH121.ok = true ∧ gridH118.ok = true)) ∧ ((gridH119.ok = true ∧ gridH126.ok = true) ∧ (gridH122.ok = true ∧ (gridL110.ok = true ∧ gridL127.ok = true)))) ∧ (((gridH117.ok = true ∧ gridL123.ok = true) ∧ (gridL120.ok = true ∧ gridL122.ok = true)) ∧ ((gridL111.ok = true ∧ gridL125.ok = true) ∧ (gridH123.ok = true ∧ (gridL108.ok = true ∧ gridH127.ok = true)))))) := by
  have hL119 : gridL119.ok = true := by decide +kernel
  have hL118 : gridL118.ok = true := by decide +kernel
  have hL116 : gridL116.ok = true := by decide +kernel
  have hL113 : gridL113.ok = true := by decide +kernel
  have hL112 : gridL112.ok = true := by decide +kernel
  have hL115 : gridL115.ok = true := by decide +kernel
  have hH115 : gridH115.ok = true := by decide +kernel
  have hH110 : gridH110.ok = true := by decide +kernel
  have hH114 : gridH114.ok = true := by decide +kernel
  have hH116 : gridH116.ok = true := by decide +kernel
  have hH120 : gridH120.ok = true := by decide +kernel
  have hL126 : gridL126.ok = true := by decide +kernel
  have hH111 : gridH111.ok = true := by decide +kernel
  have hL121 : gridL121.ok = true := by decide +kernel
  have hH113 : gridH113.ok = true := by decide +kernel
  have hH112 : gridH112.ok = true := by decide +kernel
  have hL114 : gridL114.ok = true := by decide +kernel
  have hL117 : gridL117.ok = true := by decide +kernel
  have hH125 : gridH125.ok = true := by decide +kernel
  have hH108 : gridH108.ok = true := by decide +kernel
  have hH121 : gridH121.ok = true := by decide +kernel
  have hH118 : gridH118.ok = true := by decide +kernel
  have hH119 : gridH119.ok = true := by decide +kernel
  have hH126 : gridH126.ok = true := by decide +kernel
  have hH122 : gridH122.ok = true := by decide +kernel
  have hL110 : gridL110.ok = true := by decide +kernel
  have hL127 : gridL127.ok = true := by decide +kernel
  have hH117 : gridH117.ok = true := by decide +kernel
  have hL123 : gridL123.ok = true := by decide +kernel
  have hL120 : gridL120.ok = true := by decide +kernel
  have hL122 : gridL122.ok = true := by decide +kernel
  have hL111 : gridL111.ok = true := by decide +kernel
  have hL125 : gridL125.ok = true := by decide +kernel
  have hH123 : gridH123.ok = true := by decide +kernel
  have hL108 : gridL108.ok = true := by decide +kernel
  have hH127 : gridH127.ok = true := by decide +kernel
  exact ⟨⟨⟨⟨⟨hL119, hL118⟩, ⟨hL116, hL113⟩⟩, ⟨⟨hL112, hL115⟩, ⟨hH115, ⟨hH110, hH114⟩⟩⟩⟩, ⟨⟨⟨hH116, hH120⟩, ⟨hL126, hH111⟩⟩, ⟨⟨hL121, hH113⟩, ⟨hH112, ⟨hL114, hL117⟩⟩⟩⟩⟩, ⟨⟨⟨⟨hH125, hH108⟩, ⟨hH121, hH118⟩⟩, ⟨⟨hH119, hH126⟩, ⟨hH122, ⟨hL110, hL127⟩⟩⟩⟩, ⟨⟨⟨hH117, hL123⟩, ⟨hL120, hL122⟩⟩, ⟨⟨hL111, hL125⟩, ⟨hH123, ⟨hL108, hH127⟩⟩⟩⟩⟩⟩

theorem doneL119 : gridL119.ok = true := checkedGrids.1.1.1.1.1
theorem doneL118 : gridL118.ok = true := checkedGrids.1.1.1.1.2
theorem doneL116 : gridL116.ok = true := checkedGrids.1.1.1.2.1
theorem doneL113 : gridL113.ok = true := checkedGrids.1.1.1.2.2
theorem doneL112 : gridL112.ok = true := checkedGrids.1.1.2.1.1
theorem doneL115 : gridL115.ok = true := checkedGrids.1.1.2.1.2
theorem doneH115 : gridH115.ok = true := checkedGrids.1.1.2.2.1
theorem doneH110 : gridH110.ok = true := checkedGrids.1.1.2.2.2.1
theorem doneH114 : gridH114.ok = true := checkedGrids.1.1.2.2.2.2
theorem doneH116 : gridH116.ok = true := checkedGrids.1.2.1.1.1
theorem doneH120 : gridH120.ok = true := checkedGrids.1.2.1.1.2
theorem doneL126 : gridL126.ok = true := checkedGrids.1.2.1.2.1
theorem doneH111 : gridH111.ok = true := checkedGrids.1.2.1.2.2
theorem doneL121 : gridL121.ok = true := checkedGrids.1.2.2.1.1
theorem doneH113 : gridH113.ok = true := checkedGrids.1.2.2.1.2
theorem doneH112 : gridH112.ok = true := checkedGrids.1.2.2.2.1
theorem doneL114 : gridL114.ok = true := checkedGrids.1.2.2.2.2.1
theorem doneL117 : gridL117.ok = true := checkedGrids.1.2.2.2.2.2
theorem doneH125 : gridH125.ok = true := checkedGrids.2.1.1.1.1
theorem doneH108 : gridH108.ok = true := checkedGrids.2.1.1.1.2
theorem doneH121 : gridH121.ok = true := checkedGrids.2.1.1.2.1
theorem doneH118 : gridH118.ok = true := checkedGrids.2.1.1.2.2
theorem doneH119 : gridH119.ok = true := checkedGrids.2.1.2.1.1
theorem doneH126 : gridH126.ok = true := checkedGrids.2.1.2.1.2
theorem doneH122 : gridH122.ok = true := checkedGrids.2.1.2.2.1
theorem doneL110 : gridL110.ok = true := checkedGrids.2.1.2.2.2.1
theorem doneL127 : gridL127.ok = true := checkedGrids.2.1.2.2.2.2
theorem doneH117 : gridH117.ok = true := checkedGrids.2.2.1.1.1
theorem doneL123 : gridL123.ok = true := checkedGrids.2.2.1.1.2
theorem doneL120 : gridL120.ok = true := checkedGrids.2.2.1.2.1
theorem doneL122 : gridL122.ok = true := checkedGrids.2.2.1.2.2
theorem doneL111 : gridL111.ok = true := checkedGrids.2.2.2.1.1
theorem doneL125 : gridL125.ok = true := checkedGrids.2.2.2.1.2
theorem doneH123 : gridH123.ok = true := checkedGrids.2.2.2.2.1
theorem doneL108 : gridL108.ok = true := checkedGrids.2.2.2.2.2.1
theorem doneH127 : gridH127.ok = true := checkedGrids.2.2.2.2.2.2

end SunCheck14
end

-- LocalK14R108
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need108 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 1, 256, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base108 : Fin 14 → ℕ := ![135135, 10395, 31185, 4725, 1, 945, 1, 256, 4725, 1, 1, 31185, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels108 : Panels := ⟨1, 945, 4596, [], subDigits 0x8 9856 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffff9fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (0x6027fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffdffffffffffffffffffffffffff, [5, 6, 7, 8, 9, 10, 11, 12, 13]), (0x80000000200000000000000000000000000, [6, 7, 8, 9, 10, 11, 12, 13, 14])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs108 :
    Inputs 5443200000 840 97 1620000 520928 4 0 need108 base108 gridL108 gridH108 panels108 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows108 : panels108.ok gridL108.out gridH108.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected108 : Needed14_108 :=
  bands doneL108 doneH108 inputs108 rows108
    (xs := needed14_108) (by decide +kernel)

end SunCheck14
end

-- LocalK14R110
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need110 : Fin 14 → ℕ := ![143, 11, 891, 175, 1024, 27, 1, 1, 675, 1, 7, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base110 : Fin 14 → ℕ := ![143, 9504, 28512, 175, 27648, 864, 1, 1, 21600, 1, 6048, 28512, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels110 : Panels := ⟨1, 864, 1480896, [], subDigits 0x2 16744 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xe6149419019111180c7117103d830100110460003011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1715, 1716]), (0xb00484184940864a1d10c80cdc0189c6f80490ca28028908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1716, 1724]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1714, 1719, 1721]), (0x100000000004000000000000000000100000110000000500000000000000000892f2312256ec26800122f9ac90a27ab68000000000000000000000028000a65029a213c8424323b29246100120000b201272082642013610600600440000005001040000021400210400151, [1715, 1716, 1717]), (0x4040000040000000000000400000000010400000500000000000000010400486492812c027bec906124d0c8140000000000000000000000000000049a496482c12118c004d2cb049a49bcb3496e484f24825b2416e8a8004934005960d0492403cb569a4d259248a4, [1715, 1716, 1717, 1724]), (0x400000000000000440400081000011050000000000240040000000000000000000000000040000000000040002000000040002400002000000000040010000000000001000000000000000000000000000000000, [1715, 1716, 1719]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1715, 1716, 1720]), (0x40000000000000000000000000000010100000400000008000000400000000000000000000000000000000000000009000400000000000000000000000400000000010000400000000000000000000000000040000001000001000, [1715, 1716, 1721, 1724]), (0x800000000000006208228220200008068a2824806c24a222300b2107c2340020000000000000000000000000001000019200218141291062200093108430002400000240420040000000000001000000000000008080080010040000610010010400400000010000000000, [1716, 1717, 1718]), (0x40000000000000800000000000040000000000004000000019c46418e83482600000000000000000000000000000000092694e16082492610480692cc241c0000000000008000000000008000000000000008000000008000004038000020080000000000000000000010400, [1716, 1717, 1718, 1724]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1717, 1719, 1724]), (0x200000000000000000000000000000000000000000000010000000000000000000000020000012200000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000, [1716, 1717, 1720]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1720]), (0x40000001000000000000000000000000000000000000011000002400000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1721]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1722]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1719, 1724]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1721, 1722]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1723]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1723, 1724]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1718, 1724, 1725]), (0xa32a222a6280000000000000000000021000010904000840990c21008410802809408080000900001000000000000000020004090000009101000000800000000100000810900000080200040000000900001100000800100900000900400020010900000040000000000, [1716, 1718, 1726]), (0x801008040a00040440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1719, 1721, 1724]), (0x80000000000000000000000000000000000000000000000000000000, [1716, 1719, 1726]), (0x1000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1720, 1722]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1716, 1721, 1723]), (0x100000000000200000040000024020000000000000000000000000000108820000000000000000000000001200000000040000200000000000000000000100000000000000048000001004a4000800000010080800400000410022890ca20a24a28b28308800a04a2c220a, [1717, 1718, 1719]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000080000000000000000010000000010000000000000000000080000000000000000000000000000000000, [1717, 1718, 1721]), (0x80000000, [1717, 1719, 1724]), (0x80000000000090000000000000000001000000000000000000000000040000000000000000001000000000000000000000000400000000000000, [1718, 1719, 1720]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1718, 1719, 1722]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1718, 1719, 1725]), (0x80000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000, [1718, 1723, 1725]), (0x400000000000400000000000000000000000000000000000000000000000000000000000000000000002000000080000000000200000008000, [1719, 1720, 1721])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs110 :
    Inputs 5443200000 840 172 1620000 910542 0 1 need110 base110 gridL110 gridH110 panels110 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows110 : panels110.ok gridL110.out gridH110.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected110 : Needed14_110 :=
  bands doneL110 doneH110 inputs110 rows110
    (xs := needed14_110) (by decide +kernel)

end SunCheck14
end

-- LocalK14R111
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need111 : Fin 14 → ℕ := ![143, 77, 891, 1, 5120, 27, 1, 1, 189, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base111 : Fin 14 → ℕ := ![143, 66528, 28512, 1, 138240, 864, 1, 1, 6048, 4320, 1, 28512, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels111 : Panels := ⟨1, 864, 1334016, [], subDigits 0x8 15272 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1563]), (0x1fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1564])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs111 :
    Inputs 5443200000 840 76 1620000 1218781 0 1 need111 base111 gridL111 gridH111 panels111 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows111 : panels111.ok gridL111.out gridH111.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected111 : Needed14_111 :=
  bands doneL111 doneH111 inputs111 rows111
    (xs := needed14_111) (by decide +kernel)

end SunCheck14
end

-- LocalK14R112
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need112 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base112 : Fin 14 → ℕ := ![1001, 9504, 28512, 1, 138240, 864, 1, 7, 864, 4320, 1, 28512, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels112 : Panels := ⟨1, 864, 1395360, [], subDigits 0x8 16888 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633]), (0x800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1618, 1619, 1620, 1622, 1624, 1625, 1627, 1628, 1629, 1630, 1632, 1634]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1618, 1619, 1621, 1622, 1624, 1625, 1626, 1627, 1628, 1630, 1631, 1633, 1634]), (0x8004000200000200020000000000008000200000000220020020200000228008100060000200000020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1619, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1631, 1632, 1633]), (0xdf64db1f25d35d34d7d9b597cd34bb5f6fb7dd7ddbdf35dbd955dbdd35df5976d7cd779e5d3417d95c977d75575935dbdb77df5d3c77dd75f7dd77b2dd35f7593d935d35d35f2dddd935d7fb779f5db5f67db7dd5dfdf77df5fbdffdf47d37bf5537bf5d25f7f9fd975d7db7, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629]), (0x808004000800000000000000000040000200000004208004000800040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1619, 1620, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1633]), (0x4000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200000000208000000008000, [1617, 1618, 1619, 1620, 1622, 1624, 1625, 1626, 1628, 1629, 1631, 1632, 1634, 1635]), (0x800000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1619, 1621, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633, 1634]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1622, 1624, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1618, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634]), (0x8000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1620, 1621, 1622, 1623, 1625, 1626, 1629, 1630, 1631, 1632, 1635]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1620, 1621, 1622, 1623, 1626, 1627, 1629, 1631, 1632, 1633, 1635]), (0x200000000000000020000a00008000800000000000008000000800000000800100008800a288c00220088080a0028204248020a2818800080822080d200208a2c26482020820422222c228008040a24a00020820a20008820a04200203824000080840a24800020060a20000, [1617, 1619, 1620, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1632, 1634]), (0x8000000000000000000000, [1617, 1619, 1620, 1622, 1623, 1625, 1626, 1627, 1628, 1629, 1631, 1632, 1634, 1635]), (0x200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1617, 1619, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633]), (0x200000000000000000000000000000000000000000000000000000000008000200000a00000820000800000200020000000040020800000000008000808000000800000820000000000000000000000000000000000000020000000000000200000200, [1617, 1620, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1633, 1634]), (0x8000000000000000001000000000000000000001000002000000000000000000000000000000009000040000000008, [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1618, 1620, 1621, 1622, 1623, 1624, 1626, 1627, 1628, 1630, 1632, 1633]), (0x4000000008000800000000040000000000000008004000000200000000000008000000004000000000000000000000, [1618, 1620, 1621, 1622, 1624, 1625, 1628, 1629, 1630, 1631, 1634, 1635]), (0x100000100000000a04000000000000000200200000000000000040000204024000000000000040000000000800000000000000000000000000040800000000000000000000000, [1618, 1620, 1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1633, 1635]), (0x8000000, [1619, 1620, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1634]), (0x1b00605020a2c10804406832434420100800802400000004220002c020000020000001000020240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1619, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1631, 1633]), (0x8000000000000000000000000040, [1620, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1632, 1633, 1634, 1635]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1621, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1633, 1635])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs112 :
    Inputs 5443200000 840 196 1620000 1120327 0 1 need112 base112 gridL112 gridH112 panels112 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows112 : panels112.ok gridL112.out gridH112.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected112 : Needed14_112 :=
  bands doneL112 doneH112 inputs112 rows112
    (xs := needed14_112) (by decide +kernel)

end SunCheck14
end

-- LocalK14R113
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need113 : Fin 14 → ℕ := ![143, 11, 891, 1, 5120, 27, 7, 1, 27, 5, 1, 891, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base113 : Fin 14 → ℕ := ![143, 9504, 28512, 1, 138240, 864, 7, 1, 864, 4320, 1, 28512, 11264, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels113 : Panels := ⟨1, 864, 1395360, [], subDigits 0x1 16928 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1630, 1631, 1632, 1633]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1627, 1631, 1632, 1633]), (0x20000001000800000000000000100000000008000800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1628, 1630, 1631, 1632]), (0x1000000000000000008000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1630, 1631, 1632, 1633]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1631, 1632, 1633, 1634]), (0x800000000000000000000000000000000000000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1626, 1631, 1632, 1633, 1634]), (0x200100000001000000020000000020000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000, [1616, 1617, 1618, 1619, 1620, 1621, 1622, 1624, 1625, 1626, 1628, 1631, 1632, 1634]), (0xffffffffffdffffffeff77fffffdf7effff7efffff7f6df67df7ffeffff6dffeff7fffdf5dffdefffff7fffdf6fd77d7dffe9f7ff7beffffffddfff7efffd7ffefff7deff6fdffdfdffefffffff7fffffffdfff7ffe7f77f7dffffffff7ffffffff7dffffffe7dfff7fff7ff, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1631, 1632]), (0x8000000208100008000000809201820000100008200100000020220021000008000209028028000060800840000000200008100008001000821008020020000100000000000000020008001000808200000000800000000820000001020008000800, [1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1631, 1632, 1633])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs113 :
    Inputs 5443200000 840 316 1620000 1131475 0 1 need113 base113 gridL113 gridH113 panels113 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows113 : panels113.ok gridL113.out gridH113.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected113 : Needed14_113 :=
  bands doneL113 doneH113 inputs113 rows113
    (xs := needed14_113) (by decide +kernel)

end SunCheck14
end

-- LocalK14R114
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need114 : Fin 14 → ℕ := ![1001, 11264, 891, 25, 1, 27, 1, 7, 675, 1024, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base114 : Fin 14 → ℕ := ![1001, 11264, 28512, 21600, 1, 864, 1, 7, 21600, 27648, 1, 28512, 9504, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels114 : Panels := ⟨1, 864, 2928960, [], subDigits 0x8 18044 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2a9555500000ab95dfefeeffed579bbbbf9fff7fbffdf7fffffdfbf7fffef9ffbb7ffdfbffffffefffffffffff7fffbffffffffffffbfbfffffff7ffff7ffff9bbbfdbfffbfffbffcffffbffedfff9fddbffff9ffffcf3fb743971bdbfe12551119999000, [3392, 3393, 3394]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3396, 3397]), (0x4000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3397, 3398]), (0x2000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3397, 3399]), (0x10000000000000000000000000000000000100000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3398, 3399]), (0x10000000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3399, 3401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3399, 3404]), (0xadfaebfedfefbef956aaaaffeeb046a2000110002a864040060008040020800000200080001060040800200000000100000000000000040000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3400]), (0x520500000010410400000000104000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000000, [3392, 3393, 3402]), (0x100000000000000000000000, [3393, 3394, 3397, 3402]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3399]), (0x100000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3403]), (0x400000000000000000000000000000000000000000000000000000000000, [3393, 3394, 3398, 3404]), (0x80000000000000000004000000000000000004044024000400000020000000120006022400006000030c048ac28e02401e9aaaec6662fff, [3393, 3394, 3400]), (0x4000004004020004000, [3393, 3394, 3401]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [3393, 3398, 3400]), (0x4000000000000000000000, [3393, 3400, 3401]), (0x4000000000000000000000000000000000000000000000000000, [3393, 3403, 3405])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs114 :
    Inputs 5443200000 840 7 1620000 1033264 0 2 need114 base114 gridL114 gridH114 panels114 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows114 : panels114.ok gridL114.out gridH114.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected114 : Needed14_114 :=
  bands doneL114 doneH114 inputs114 rows114
    (xs := needed14_114) (by decide +kernel)

end SunCheck14
end

-- LocalK14R115
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need115 : Fin 14 → ℕ := ![143, 11264, 891, 1, 35, 27, 1, 1, 27, 5120, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base115 : Fin 14 → ℕ := ![143, 11264, 28512, 1, 30240, 864, 1, 1, 864, 138240, 1, 6237, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels115 : Panels := ⟨1, 864, 2538432, [], subDigits 0x4 18412 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000800000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2938, 2939, 2940, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2952]), (0x20020020000000000000000008000000000000000000000000000000000000020000200000000000000000000000000002000020000000000820020008000000820020020000000020020000200000000000000000800000000000000000000000000000000000000000000, [2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951]), (0xfdffdffdffffdfffffffffff7f7fffffffff7fffffffffffffffffffffffffff400000000000000004007dffffffffffffdffffdf24c924100000000000000000000000000000000000000000020800000000000020020000000000020000000000000000000000000100020, [2939, 2940, 2942, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952]), (0x9ffffdfffffffffffbff820000000000000000000db36dbeff7dffdfff7ffffff7dffdffdffffffffdffdffffddf7ffffffffffffdf7dfffffffffffdfffffffffffffffffffffffffefffdf, [2939, 2940, 2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs115 :
    Inputs 5443200000 840 31 1620000 3233497 0 2 need115 base115 gridL115 gridH115 panels115 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows115 : panels115.ok gridL115.out gridH115.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected115 : Needed14_115 :=
  bands doneL115 doneH115 inputs115 rows115
    (xs := needed14_115) (by decide +kernel)

end SunCheck14
end

-- LocalK14R116
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need116 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 25, 1792, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base116 : Fin 14 → ℕ := ![1001, 275, 28512, 1, 1, 864, 21600, 48384, 864, 1, 1, 22275, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels116 : Panels := ⟨1, 864, 2723328, [], subDigits 0x8 19844 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x100000000000000000000000000000000000000000000000000000000000000000000000, [3153, 3154, 3155, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164]), (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff7fffffffffffffffffffffffffffffffff79c7c718000000000000000000000, [3153, 3154, 3155, 3157, 3158, 3160, 3161, 3162, 3163, 3164, 3165]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3153, 3154, 3155, 3157, 3158, 3160, 3161, 3162, 3164, 3165, 3168]), (0x863838e7fffffffffffffffffffff, [3154, 3155, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165]), (0x800000000000000000000000000000000000000000000000000000000000000, [3154, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs116 :
    Inputs 5443200000 840 49 1620000 2502094 0 2 need116 base116 gridL116 gridH116 panels116 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows116 : panels116.ok gridL116.out gridH116.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected116 : Needed14_116 :=
  bands doneL116 doneH116 inputs116 rows116
    (xs := needed14_116) (by decide +kernel)

end SunCheck14
end

-- LocalK14R117
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need117 : Fin 14 → ℕ := ![143, 275, 891, 1, 1, 189, 6400, 1, 27, 1, 1, 22275, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base117 : Fin 14 → ℕ := ![143, 51975, 31185, 1, 1, 1890, 6400, 2, 1890, 1, 40, 155925, 10395, 135135]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels117 : Panels := ⟨1, 945, 1236457, [], subDigits 0x4 14544 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs117 :
    Inputs 5443200000 840 394 1620000 3761733 0 1 need117 base117 gridL117 gridH117 panels117 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows117 : panels117.ok gridL117.out gridH117.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected117 : Needed14_117 :=
  bands doneL117 doneH117 inputs117 rows117
    (xs := needed14_117) (by decide +kernel)

end SunCheck14
end

-- LocalK14R118
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need118 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27, 6400, 7, 27, 1, 1, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base118 : Fin 14 → ℕ := ![1001, 52800, 891, 1, 1, 8640, 19200, 6720, 8640, 1, 1, 22275, 10560, 137280]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels118 : Panels := ⟨1, 960, 1350720, [], subDigits 0x8 16840 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1411, 1415, 1418]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1411, 1415, 1418, 1419]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1410, 1415, 1417, 1419]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1407, 1408, 1411, 1413, 1416, 1417, 1418]), (0x8000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1409, 1410, 1411, 1412, 1419]), (0x200000040000000000000000000000000000040000000000, [1408, 1409, 1410, 1411, 1413, 1418]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1409, 1410, 1415, 1418, 1419]), (0x1000001000000000000000000000000000001000000000000000000000001000000000000000000200000000000000000000000000000000001000000000000000000008000000000000200000000000000000000000000000000000000000000000000000, [1408, 1410, 1411, 1412, 1415, 1418]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1411, 1416, 1417, 1418, 1419]), (0x1000000000000000000000000001000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1412, 1415, 1418, 1419]), (0x40000000000200000000001000000000000000000000000000000000000000000000000000040000001000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000, [1408, 1410, 1413, 1416, 1417, 1418]), (0xc53dffffbffffe0c0000ffbfffa3ff7dfffffdb7fffff7fff, [1408, 1411, 1415, 1416, 1418, 1420]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1410, 1411, 1412, 1414, 1419]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1410, 1411, 1413, 1414, 1418]), (0x200000008000000000000000000000000000000000000000000000000000200000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [1409, 1411, 1412, 1413, 1414, 1417, 1418]), (0x80000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000008000, [1409, 1411, 1413, 1414, 1417, 1418]), (0xc079dff6fffffedffffffffffeffff7ffffffffffffefffdfffbfff7fffffffffffeffffffffffbfff7ffedf7dfffffffffffffbfffdffffffffffedfeffffbfff7ffedfffffff7ffefffffffffdffff38c20000000001f3ffff0040005c008000000000000000000, [1410, 1411, 1412, 1413, 1414, 1415]), (0xffefbffffff7ffffffdffffffffffed3f822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000208000000000, [1411, 1412, 1413, 1414, 1415, 1416])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs118 :
    Inputs 5443200000 840 154 1620000 2485553 0 1 need118 base118 gridL118 gridH118 panels118 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows118 : panels118.ok gridL118.out gridH118.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected118 : Needed14_118 :=
  bands doneL118 doneH118 inputs118 rows118
    (xs := needed14_118) (by decide +kernel)

end SunCheck14
end

-- LocalK14R119
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need119 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27, 1, 6400, 27, 1, 1, 6237, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base119 : Fin 14 → ℕ := ![143, 10560, 22275, 1, 6720, 8640, 1, 19200, 8640, 1, 1, 6237, 52800, 137280]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels119 : Panels := ⟨1, 960, 1345920, [], subDigits 0x4 17016 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1407, 1408, 1410, 1413, 1415, 1417]), (0x249248249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1408, 1409, 1410, 1412, 1413, 1414, 1416]), (0x9b6cb0cb6db6c880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffff6c9000000, [1402, 1405, 1406, 1409, 1410, 1413, 1414, 1416, 1417]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407, 1410, 1413, 1414, 1415, 1417]), (0x107100000137ffffffffffffffefffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000936ffffff, [1404, 1405, 1406, 1408, 1409, 1410, 1411, 1413, 1415, 1416]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1404, 1405, 1406, 1408, 1409, 1411, 1412, 1413, 1414, 1416, 1417])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs119 :
    Inputs 5443200000 840 73 1620000 2815585 0 1 need119 base119 gridL119 gridH119 panels119 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows119 : panels119.ok gridL119.out gridH119.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected119 : Needed14_119 :=
  bands doneL119 doneH119 inputs119 rows119
    (xs := needed14_119) (by decide +kernel)

end SunCheck14
end

-- LocalK14R120
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need120 : Fin 14 → ℕ := ![34749, 77, 11, 243, 5, 1, 81, 256, 7, 1215, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base120 : Fin 14 → ℕ := ![34749, 10395, 11, 8505, 945, 1, 2835, 256, 945, 8505, 1, 11, 93555, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels120 : Panels := ⟨1, 945, 1460151, [], subDigits 0x2 15200 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40080000000400001002000000010000040000000000400000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1551, 1553]), (0x400000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000400000000000000010040080000000000401000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1551, 1556]), (0x80000000400000002000000000000000000100000400000000000000010020000080000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1547, 1552, 1554]), (0x200000000000000000000000000000000000000000800000008000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1549, 1550, 1551]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1549, 1551, 1556]), (0x60184100700a00c0080510a0040100200601c0180000821801002104000000030060080100200000002004000000008000060080000000000000000000000000000000000000000000c0180210000000801000000000000000080000000000000000000000000000000000000000000000000000000, [1545, 1546, 1550, 1551, 1553]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1546, 1551, 1553, 1556]), (0x20000000100000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1549, 1552, 1554]), (0x109000000800040104100000400a00000008000000000000004000000001002000000000000000040004000000000000002008000000000000004000000000000000000000000000000004200400000000000100000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1547, 1550, 1551, 1552]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1548, 1549, 1550, 1552]), (0x10000000000020000c00001000000808010000040080020200c00000000000000000000040080000000001000000200800000000000000000200000000000000008031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1545, 1549, 1550, 1551, 1552]), (0x8000000000000000000000000000000000000000008000000200000000000000000000000000000000000000000000000000000, [1545, 1550, 1551, 1552, 1553]), (0x200000000000000000000020000000000200000001002000000000000000000000000400800002000000010020000080100200000001000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1547, 1548, 1551, 1553]), (0x400000004008000000040000000000200001000000000000020040000000200600c010010040080100000400400802004000010010000000080, [1546, 1547, 1548, 1551, 1556]), (0x40000000200000800000004000000000040080000000000001002000008000000000000000200000001002004000010000000000000200400800002000000000000000000000000000800000000000010000000080100200400801002004000010000040000000200400800002000000000000040, [1546, 1547, 1548, 1552, 1554]), (0xc0080100400c01802006008010030060080080000000401002006004010030060080000100400400802002008010030060080180100400000802002000000020000000100000000000000000000000000000000100000000800000000000000020000000000000000000000000000000000000000000, [1546, 1547, 1549, 1550, 1551]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1547, 1549, 1550, 1554]), (0x200000000000000000000000000000080000000000000000000000000000000000000000000000000008000000000000000200000800000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1549, 1550, 1551]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1549, 1551, 1553]), (0x8000000020000080000000000000000000000000000000000000000001000000000000000000080000, [1546, 1548, 1549, 1551, 1556]), (0x4008280030060082100200000c2080200600c210510200002984208400c0184000214c080020a6008018110041082084200000c280030861402084308000c2184000610c280420868000180248400c2184208610c28042086148018030a400c21a5008490c2904308610001a0308000021a0008410, [1546, 1548, 1550, 1551, 1553]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1548, 1551, 1552, 1553]), (0x40000000200400800000004000000000000080100000400801000000008010000000080100200400001002004000010020, [1546, 1548, 1551, 1553, 1556]), (0x8000000000000000000000020040000000000200400000000000000010000080180200400400000000000010020000000080000000000000006008010010000000000000600c000020020000100110400000801004004000000060080100100000c0180204600c00001006208, [1546, 1549, 1550, 1551, 1553]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [1546, 1549, 1551, 1553, 1554]), (0x80000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001006000000, [1546, 1550, 1551, 1552, 1553]), (0x1000004008000000000000000200000001000000008000000040000000200000001000004008000000040000000000000000000000000000020040000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1548, 1549, 1550, 1551, 1555]), (0x1000000000010000000080100000000001000000000000000040000000200000801000000008000000040000100200000001000000008000000000000, [1547, 1548, 1549, 1551, 1556]), (0x8010020000000000000000800000000000000000040000000000000800000000000000020040080100000000001000004000010000040080000000000001000000008000000040000000000000000000000000000000000000000000000000000004000010000000, [1547, 1548, 1549, 1552, 1554]), (0xb0100300c000010020040081100300500900002006804010020040080100200508d01023805808110004060880100300500e110020408090100340000301002007008000030050000100240000201002004008000038040000040204400a11002005008010028000000140204400e1180200500900, [1547, 1548, 1550, 1551, 1552]), (0x10020000000100000000800000004008000000000080100000000800000004000010000000000100200000001000000000000000040000000000400800002004008010020000000100000000001000000000010020000000000200000000002004000000020040000000000000000000000008000000, [1547, 1548, 1551, 1552, 1553]), (0x200040000000000000000000000000000000000001000000000000000000000000000000041000000000000004040000100040000001002000000000020040000000040000001000004009000000008010100000000000000000000000020040000000000000040000000000, [1547, 1549, 1550, 1551, 1552]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1550, 1551, 1554, 1555]), (0x100000000000000000000000000000000000000000000000000000000000000000, [1547, 1549, 1551, 1554, 1556]), (0x20000000000000000000000000000000000000000000000000000000000000, [1547, 1550, 1551, 1552, 1554]), (0x6004000008020040080100000001800003004000008068000000100000000a010022040080100600200003202004008010020050080200280400803c0000c01801003004800008028000180180200400801002004000030020000080100200c00a0120220400c818028040088100220440a01003, [1548, 1549, 1550, 1551, 1552]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1555]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1548, 1549, 1550, 1551, 1556]), (0x8000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000, [1548, 1549, 1551, 1552, 1553]), (0x40000000000000000000000000000000000000000000000000000000000000000000000100000000001000000000000000000000000000000000000000000000000000000000200000000000000000000, [1548, 1550, 1551, 1552, 1553]), (0x8000000000000000000000000000000008000020000000000200000000002000000000020000000000000000000000000008000020000080100000000001000000008000020000, [1548, 1550, 1552, 1553, 1555]), (0x100000800000000000000000000000000000000800000000004000010010000000300000c00000000004000000000000040000000000000000004000000000000040200000801000000004000000020000000100000000800000004, [1549, 1550, 1551, 1552, 1553]), (0x40000, [1549, 1550, 1551, 1554, 1556]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1550, 1553, 1554, 1555]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1549, 1551, 1552, 1553, 1554]), (0x2000000000000000000000000000000000000000, [1550, 1551, 1552, 1553, 1554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs120 :
    Inputs 5443200000 840 321 1620000 1267274 2 1 need120 base120 gridL120 gridH120 panels120 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows120 : panels120.ok gridL120.out gridH120.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected120 : Needed14_120 :=
  bands doneL120 doneH120 inputs120 rows120
    (xs := needed14_120) (by decide +kernel)

end SunCheck14
end

-- LocalK14R121
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need121 : Fin 14 → ℕ := ![1001, 2673, 11, 1, 1215, 1, 256, 567, 1, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base121 : Fin 14 → ℕ := ![1001, 85536, 11, 1, 38880, 1, 6912, 18144, 1, 4320, 7776, 11, 9504, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels121 : Panels := ⟨1, 864, 1411776, [], subDigits 0x8 18472 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs121 :
    Inputs 5443200000 840 266 1620000 1092120 0 1 need121 base121 gridL121 gridH121 panels121 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows121 : panels121.ok gridL121.out gridH121.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected121 : Needed14_121 :=
  bands doneL121 doneH121 inputs121 rows121
    (xs := needed14_121) (by decide +kernel)

end SunCheck14
end

-- LocalK14R122
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need122 : Fin 14 → ℕ := ![143, 11264, 6237, 1, 5, 27, 1, 1, 27, 35840, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base122 : Fin 14 → ℕ := ![123552, 11264, 6237, 1, 4320, 864, 1, 1, 864, 35840, 1, 28512, 9504, 123552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels122 : Panels := ⟨1, 864, 3261, [], subDigits 0x1 18864 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffbffffffffffffffffffffffffffffff80000009bfffffffdfffbffc90000000000000000000400000000000c009201000000001000040004000000000000000000000000000000000200000, [4, 5, 6, 7, 8]), (0x7ffffff640000000000000036dffffffffffffffffffbfffbfffffff3ff6dfeffffffffeffffbfffbfdfffdffff7ffffffff7fb6ffcfffffffdfffdf, [4, 5, 6, 7, 9, 12]), (0x4000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9]), (0x400000000000000000000000000000000020002000080000000080490010000000000020, [5, 6, 7, 8, 9, 12]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 7, 8, 9, 10, 11]), (0x20004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 10]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, [6, 7, 8, 9, 11, 12])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs122 :
    Inputs 5443200000 840 271 1620000 2408692 3 0 need122 base122 gridL122 gridH122 panels122 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows122 : panels122.ok gridL122.out gridH122.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected122 : Needed14_122 :=
  bands doneL122 doneH122 inputs122 rows122
    (xs := needed14_122) (by decide +kernel)

end SunCheck14
end

-- LocalK14R123
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need123 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 256, 81, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base123 : Fin 14 → ℕ := ![143, 18711, 11, 1, 9720, 1, 34560, 3240, 7560, 1080, 9720, 11, 11880, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels123 : Panels := ⟨1, 1080, 5948640, [], subDigits 0x4 16072 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4088140280100a81502a01400805022054080010280400280100a004020000000140000000000000814020014088040220100a81002a0540881102a0400a815022014028110280100881502a0400a80502200402800020000008150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5510, 5511, 5518]), (0x2000000000000000000000200000800002000000010000040000100000400000002000008010020000080000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5510, 5511, 5521]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5511, 5512, 5519]), (0x80100200000800002000000000000000080100200000001002004008010000040080000200400801002004008010000000080100200400001002000008010000040000000200400800002000008010000000080000200000801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5509, 5511, 5518, 5519]), (0x10020040080100200400801002004008010000040000000000000001000000000000000040000100200000800000000008000020040080100000400801002000008010000000080100200400001000004000000000000080000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5512, 5518]), (0x400801002004008010020000000100000400801000000008000020000000100000000000000000008000020000080100200000800002004000010020000080100000400800000004000010020000080100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5513, 5518]), (0x1000000000000000000000000000000024000000104000000000000104000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5510, 5511, 5515]), (0x20040080100200400801002004008010020040080100200400801002004008010020040080100200400801002000008010020040080100000400001002000008010020000080100200400801002000000010000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5508, 5515, 5516, 5517]), (0x100200400841002004008000020000080100200000801000004000000020040004100000000801000004008000020040080100200400801002004008010020040080100200400841002004008010020040080100200000801080004000010020040080100000000801000004000000020000000100000000801000004000000020040000100000, [5509, 5510, 5511, 5513, 5514]), (0x4008010000000080100200400801002004008010020000000100000400000080004800000020000000000000000800082000008410020042084100210400801082404800410020042080100010400100082504809410825042080120050480940000504801412804002094120200400840082500800412824000000108000420000002500a004, [5509, 5510, 5511, 5514, 5518]), (0x200400000000000000000000000000000000400800002000008010000000080100000400801002004000010000040000000000000000000000000000000000080000000000000002000008010000000000000000000000082000200010820002080000210400000080100200010000042080000010420840002100008410800040080, [5509, 5510, 5511, 5514, 5521]), (0x1000000000000000040000000000000000000000000000000040000000000000001000004000000000040000000200400001000000000010020040000100200400001000000000000020040000100000000000, [5509, 5510, 5511, 5516, 5518]), (0x4008010420041080104200410801042004008010420840080100200400821002004008010020040080100200400801042004008010020040080100200400821002000008010020040080100200400801002004108010020040080100200400801002004008010020040080104200400801002004008010020040080100200400801002004008, [5509, 5511, 5512, 5516]), (0x1000004000000020040000000000400000002004008010020040080100200400801002000008010020000080100000400801002004008010020040080100, [5509, 5511, 5514, 5518, 5519]), (0x8000020000000000000000000000000000000000000000100000000000000000000000020000000000000000800000004000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200000000000000000000000000000000, [5509, 5511, 5516, 5518]), (0x2004000000000410801040000000810402004082100208410881002280000a11422044082010020410001100004400000000000000000000000000000000000000002004000000000000000000000000000402000002000028000080102000000a0040200408a000008410881042080000a1040200400a110208410881002280400a11, [5509, 5511, 5516, 5521]), (0x200000800000000000000000000000000000000000000000000000000000000000000000800000004000000000000000000000400000000000000000000000000100000000000002000000000000040, [5509, 5512, 5515, 5516, 5517]), (0x200000000000004000000000040000000000000800000000000000000040000100200000001002000008010020040080000200400801000000000000000040000100200000001000000000000000, [5510, 5511, 5512, 5514, 5518]), (0x40000000200000000000000000000000040000000200400001000000008010020000000000000400001000004008010020000000100200400000000000000000020000000100000000, [5510, 5511, 5513, 5514, 5518]), (0x20000000000000000000000000000000000000000000000000008000000000000000000000001000000000000000000000000000000000000000000000000000004100000000000000100000000000000000000000000000000000000000000000000000000000, [5510, 5511, 5514, 5515]), (0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002, [5510, 5514, 5515, 5517]), (0x80000200400800002000008010020000080000000400001002004000010000000000000000000000000000000000020000000000000000000002000008010020000000000000000000000000000000000000000000000000000002004008010020000080000000400800002004008010020, [5511, 5512, 5516, 5521]), (0x200000000000000000000000040080000200000000002000000010000040080000200400801002004000010000040000000000400001000000000000000000000000000000000002000008000000000000000000000000002004000000000040080000200000800002000000000000040080000000000801002084008010000040080000200400, [5511, 5513, 5516, 5521]), (0x4000000000000000000000000000000004000000000040000000000000000000004008000020040080100200000001002000008010020040080100200000801002004008010020040080000200400801000004008010020000, [5515, 5516, 5517, 5520])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs123 :
    Inputs 5443200000 840 146 1620000 1049479 0 4 need123 base123 gridL123 gridH123 panels123 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows123 : panels123.ok gridL123.out gridH123.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected123 : Needed14_123 :=
  bands doneL123 doneH123 inputs123 rows123
    (xs := needed14_123) (by decide +kernel)

end SunCheck14
end

-- LocalK14R125
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need125 : Fin 14 → ℕ := ![34749, 11, 77, 243, 5, 1, 20736, 1, 1, 8505, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base125 : Fin 14 → ℕ := ![34749, 8448, 59136, 62208, 3840, 1, 20736, 1, 1, 8505, 1, 8448, 2673, 109824]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels125 : Panels := ⟨1, 768, 1306249, [], addDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 10428 0x0, [(0x5540000000000000000000bfffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1700, 1701, 1703, 1704, 1705, 1707]), (0xaabfffffffffffffffffff40001ffffffffffffffffffffffffffffffffffff77ffffffff7ffffffffff7fffffffffffffffffffffffffffffffffff7fffffeffffffffffffffffffff7fdffdfffffffffffdfffffffffffffffffdfffffffff, [1701, 1702, 1703, 1704, 1705, 1706]), (0x100000000000000000000000000000000000000000000000000000002000000000, [1701, 1702, 1703, 1704, 1705, 1707, 1708]), (0x80000000080000000000800000000000000000000000000000000000000000000000000000000000000002002000000000002000000000000000000000000000, [1701, 1703, 1704, 1705, 1706, 1707]), (0x800000000000000000000000000000000000000000000000000000000800000000000000000000000000800000000000000000000000000000000000000000000, [1702, 1703, 1704, 1705, 1706, 1707, 1708])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs125 :
    Inputs 5443200000 840 306 1620000 2082411 5 1 need125 base125 gridL125 gridH125 panels125 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows125 : panels125.ok gridL125.out gridH125.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected125 : Needed14_125 :=
  bands doneL125 doneH125 inputs125 rows125
    (xs := needed14_125) (by decide +kernel)

end SunCheck14
end

-- LocalK14R126
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need126 : Fin 14 → ℕ := ![34749, 11, 11, 6075, 7, 1, 20736, 1, 25, 243, 1, 77, 2673, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base126 : Fin 14 → ℕ := ![34749, 9504, 11, 6075, 6048, 1, 20736, 1, 21600, 7776, 1, 66528, 85536, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels126 : Panels := ⟨1, 864, 1359238, [], addDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 8416 0x0, [(0x420800002900000002100012002080000000010880000000000000002000800000000000000080082000080020820000000080080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1577]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1580]), (0xf6fb0f5eede46b4d4e6090ee444391c086822882aa268840c82420121c0082233a82babcfafb44675f7cf6676ec473c4964d2c224826d80924121000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1576, 1581]), (0x10000000002000000000000000000000000000000000000000000000000000000000000000002000000000100000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1575, 1578, 1581]), (0x404144104051560a218a08a0826c4c440514010004002b800001019800210408489042d52540036009e4c1402000000000000000000000000000000000000000000000036fd400000000000000000000000000000000000000000000, [1573, 1574, 1576, 1578, 1582, 1585]), (0x10000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1577, 1579, 1582]), (0x1000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1578, 1579, 1582, 1585]), (0x10000000010000000000002000000000000000000001000000000000000000000000000000000001080010000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1578, 1581, 1582]), (0x2000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1579, 1583, 1585]), (0x10000080000000010000000001000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1574, 1583, 1584, 1585]), (0x80080400080400000008000004000080000002040000000000010000010080000000000000000000000000001000000400000200000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000, [1573, 1575, 1576, 1577, 1578]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1575, 1577, 1578, 1580]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1573, 1576, 1578, 1581, 1583]), (0x800020020000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000008000000000000000402000000080000080000000100020800000000100000800000002000000000000002, [1574, 1575, 1576, 1577, 1578]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1575, 1576, 1577, 1578, 1581]), (0x4000000410000000000104000000010104000440000000000000000001000000001020000000800924000001a48f01cf5f541055e4b75c86f05f3c9ca136ff6db4e459704000a35e4155d8622d16fca4845770dfd445875f3516450fd, [1574, 1575, 1576, 1578, 1582, 1585]), (0x400, [1574, 1575, 1576, 1579, 1582]), (0x20000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000080000000800000000000800000000000000000000000000000000000000000000000000, [1574, 1575, 1576, 1579, 1585]), (0x80000000000000000000000000000000000000, [1574, 1575, 1577, 1579, 1580, 1581]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1575, 1577, 1579, 1582]), (0x420000000000000000000000000000000000000002000000000000000000000000000000000000000000000000080010000, [1574, 1575, 1579, 1581, 1583]), (0x80202000000000000000800000000000000100000000000000002000000000000000000000000000800000000, [1574, 1575, 1579, 1583, 1585]), (0x100010000000000000000000000000000000000000000000000000000000000000000000000420000000002000000100200000002000000000000010802000012000001000000000000000000000800004008000, [1574, 1575, 1583, 1584, 1585]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000, [1574, 1576, 1577, 1579, 1581]), (0x90040211209049221964a01b2904c310804920800000105044104494180008080280002000000008000080000000000200001008201040080012005930b430208a4ea01348a2080d200243040100000a08260200000c810c22030c92e8005a73a08020209a60a0002802a00, [1574, 1576, 1578, 1579, 1581]), (0x1000000400000000000000000000000000000000000000000200000000000000000000010000000001210000000000080000001000080000000000000080400000010000000000000000400000000, [1574, 1576, 1578, 1579, 1582, 1585]), (0x2000000000000000000000080000000000000080000, [1574, 1576, 1578, 1581, 1584]), (0x20000000000000000000, [1574, 1576, 1579, 1580, 1585]), (0x1100010001000000000000000000200000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000, [1574, 1576, 1579, 1582, 1585]), (0x400000000000000000000000000000000000000000000000000000000000000, [1574, 1576, 1583, 1584, 1585]), (0x80000000000000000000000410000000000000000000010000002000000010008000000000000000, [1574, 1577, 1578, 1579, 1582, 1585]), (0x10000000000000000000000000000000000000000000000000000000000000000, [1574, 1577, 1579, 1582, 1585]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1578, 1579, 1582, 1583, 1585]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1574, 1578, 1579, 1583, 1585]), (0x10000000000040000400000000000000000000000000000000000000000000000000000000008000000000000010048000000000200000000000000000400000001000008040001201000008120100, [1575, 1576, 1577, 1578, 1580]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1576, 1577, 1580, 1583]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1576, 1577, 1581, 1583]), (0x80000000000000000000000000000000000000000, [1575, 1577, 1578, 1580, 1581, 1583])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs126 :
    Inputs 5443200000 840 402 1620000 2223880 2 1 need126 base126 gridL126 gridH126 panels126 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows126 : panels126.ok gridL126.out gridH126.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected126 : Needed14_126 :=
  bands doneL126 doneH126 inputs126 rows126
    (xs := needed14_126) (by decide +kernel)

end SunCheck14
end

-- LocalK14R127
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need127 : Fin 14 → ℕ := ![143, 18711, 11, 1, 1215, 1, 1, 20736, 7, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base127 : Fin 14 → ℕ := ![143, 18711, 11, 1, 9720, 1, 1, 103680, 7560, 1080, 9720, 11880, 11880, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels127 : Panels := ⟨1, 1080, 5637600, [], addDigits 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 7784 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5220, 5221, 5225, 5226]), (0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [5221, 5223, 5224, 5225, 5226])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs127 :
    Inputs 5443200000 840 41 1620000 1675764 0 4 need127 base127 gridL127 gridH127 panels127 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows127 : panels127.ok gridL127.out gridH127.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected127 : Needed14_127 :=
  bands doneL127 doneH127 inputs127 rows127
    (xs := needed14_127) (by decide +kernel)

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
theorem item108_0 : Run 14 5443200000 (5443200000/4) 158022863 166977683 :=
  selected108 (needed14_108[0]) (List.getElem_mem _)
theorem item110_0 : Run 14 5443200000 (5443200000/4) 282614286 294018222 :=
  selected110 (needed14_110[0]) (List.getElem_mem _)
theorem item111_0 : Run 14 5443200000 (5443200000/4) 126343261 137536381 :=
  selected111 (needed14_111[0]) (List.getElem_mem _)
theorem item112_0 : Run 14 5443200000 (5443200000/4) 320516071 333234151 :=
  selected112 (needed14_112[0]) (List.getElem_mem _)
theorem item113_0 : Run 14 5443200000 (5443200000/4) 514642963 527677267 :=
  selected113 (needed14_113[0]) (List.getElem_mem _)
theorem item114_0 : Run 14 5443200000 (5443200000/4) 17696368 27965872 :=
  selected114 (needed14_114[0]) (List.getElem_mem _)
theorem item115_0 : Run 14 5443200000 (5443200000/4) 57897913 69363193 :=
  selected115 (needed14_115[0]) (List.getElem_mem _)
theorem item116_0 : Run 14 5443200000 (5443200000/4) 85741582 99029902 :=
  selected116 (needed14_116[0]) (List.getElem_mem _)
theorem item117_0 : Run 14 5443200000 (5443200000/4) 648723828 655787703 :=
  selected117 (needed14_117[0]) (List.getElem_mem _)
theorem item118_0 : Run 14 5443200000 (5443200000/4) 257348273 268134833 :=
  selected118 (needed14_118[0]) (List.getElem_mem _)
theorem item118_1 : Run 14 5443200000 (5443200000/4) 256524593 257347313 :=
  selected118 (needed14_118[1]) (List.getElem_mem _)
theorem item119_0 : Run 14 5443200000 (5443200000/4) 125453185 137412865 :=
  selected119 (needed14_119[0]) (List.getElem_mem _)
theorem item120_0 : Run 14 5443200000 (5443200000/4) 524826299 535652219 :=
  selected120 (needed14_120[0]) (List.getElem_mem _)
theorem item121_0 : Run 14 5443200000 (5443200000/4) 436370136 447974520 :=
  selected121 (needed14_121[0]) (List.getElem_mem _)
theorem item122_0 : Run 14 5443200000 (5443200000/4) 442486228 457727188 :=
  selected122 (needed14_122[0]) (List.getElem_mem _)
theorem item123_0 : Run 14 5443200000 (5443200000/4) 244253599 254929399 :=
  selected123 (needed14_123[0]) (List.getElem_mem _)
theorem item125_0 : Run 14 5443200000 (5443200000/4) 505812651 506749611 :=
  selected125 (needed14_125[0]) (List.getElem_mem _)
theorem item125_1 : Run 14 5443200000 (5443200000/4) 506862507 507272619 :=
  selected125 (needed14_125[1]) (List.getElem_mem _)
theorem item126_0 : Run 14 5443200000 (5443200000/4) 660736168 667508200 :=
  selected126 (needed14_126[0]) (List.getElem_mem _)
theorem item127_0 : Run 14 5443200000 (5443200000/4) 76502484 84738564 :=
  selected127 (needed14_127[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  exact ⟨⟨⟨⟨orient (d := 4) item108_0 (by decide),orient (d := 4) item110_0 (by decide)⟩,⟨orient (d := 4) item111_0 (by decide),⟨orient (d := 4) item112_0 (by decide),orient (d := 4) item113_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item114_0 (by decide),orient (d := 4) item115_0 (by decide)⟩,⟨orient (d := 4) item116_0 (by decide),⟨orient (d := 4) item117_0 (by decide),orient (d := 4) item118_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 4) item118_1 (by decide),orient (d := 4) item119_0 (by decide)⟩,⟨orient (d := 4) item120_0 (by decide),⟨orient (d := 4) item121_0 (by decide),orient (d := 4) item122_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item123_0 (by decide),orient (d := 4) item125_0 (by decide)⟩,⟨orient (d := 4) item125_1 (by decide),⟨orient (d := 4) item126_0 (by decide),orient (d := 4) item127_0 (by decide)⟩⟩⟩⟩⟩
