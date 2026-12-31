import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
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

def needed14_153 : List (ℕ × ℕ) := [(951337,12506797)]

def Needed14_153 : Prop := Band 14 5443200000 840 196 1296000 needed14_153

def needed14_154 : List (ℕ × ℕ) := [(5643015,12578343)]

def Needed14_154 : Prop := Band 14 5443200000 840 295 1296000 needed14_154

def needed14_156 : List (ℕ × ℕ) := [(4190789,10500869)]

def Needed14_156 : Prop := Band 14 5443200000 840 58 1296000 needed14_156

def needed14_159 : List (ℕ × ℕ) := [(5154863,13700687), (14350091,14412839), (13701443,13721855)]

def Needed14_159 : Prop := Band 14 5443200000 840 409 1296000 needed14_159

def needed14_160 : List (ℕ × ℕ) := [(5207237,9003977)]

def Needed14_160 : Prop := Band 14 5443200000 840 218 1296000 needed14_160

def needed14_162 : List (ℕ × ℕ) := [(6756281,10471211)]

def Needed14_162 : Prop := Band 14 5443200000 840 352 1296000 needed14_162

def needed14_164 : List (ℕ × ℕ) := [(16745635,16876315), (17337475,17373115)]

def Needed14_164 : Prop := Band 14 5443200000 840 412 2160000 needed14_164

def needed14_165 : List (ℕ × ℕ) := [(23325395,23638739), (23643347,23683667), (23180243,23212499)]

def Needed14_165 : Prop := Band 14 5443200000 840 409 2160000 needed14_165

def needed14_167 : List (ℕ × ℕ) := [(7896778,20019238)]

def Needed14_167 : Prop := Band 14 5443200000 840 235 2160000 needed14_167

def needed14_168 : List (ℕ × ℕ) := [(7955879,19888583)]

def Needed14_168 : Prop := Band 14 5443200000 840 232 2160000 needed14_168

def needed14_169 : List (ℕ × ℕ) := [(3717260,9399020)]

def Needed14_169 : Prop := Band 14 5443200000 840 1 810000 needed14_169

def needed14_170 : List (ℕ × ℕ) := [(2068107,8268747), (8269227,8437707)]

def Needed14_170 : Prop := Band 14 5443200000 840 10 810000 needed14_170

def needed14_171 : List (ℕ × ℕ) := [(51768787,51872467)]

def Needed14_171 : Prop := Band 14 5443200000 840 412 6480000 needed14_171

def needed14_172 : List (ℕ × ℕ) := [(42655669,53522917)]

def Needed14_172 : Prop := Band 14 5443200000 840 832 6480000 needed14_172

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
def gridL154 : Grid := ⟨9, 1426, 1, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399]), [(9, (.dup 1001 .one)), (8, (.both (.dup 88 (.both (.dup 176 (.add 33 (.both (.dup 44 .one) (.add 396 .one)))) (.both (.dup 11 (.dup 55 .one)) (.add 286 (.both (.dup 165 .one) (.add 495 .one)))))) (.add 22 (.both (.both (.dup 165 (.both (.dup 99 (.add 198 .one)) .one)) (.add 22 (.dup 220 .one))) (.add 660 (.both (.dup 66 (.add 132 (.dup 99 .one))) (.both (.dup 286 (.add 77 (.dup 330 .one))) .one))))))), (0, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 124 (.dup 40 .one))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 38 (.both (.dup 11 .one) (.add 35 (.dup 55 .one))))))) (.both (.dup 36 (.add 26 (.both (.dup 18 (.add 81 .one)) (.dup 27 .one)))) (.both (.dup 4 .one) (.add 63 (.dup 48 .one)))))) (.add 188 (.both (.both (.dup 64 (.add 3 (.both (.dup 8 (.add 24 .one)) (.both (.dup 128 .one) (.add 256 .one))))) (.both (.dup 72 (.add 54 (.both (.dup 9 .one) (.add 117 (.dup 144 .one))))) (.both (.dup 60 (.add 21 (.dup 210 .one))) (.both (.dup 7 (.add 371 .one)) (.both (.dup 27 (.add 189 .one)) (.dup 297 .one)))))) (.add 451 (.both (.dup 192 (.add 8 (.both (.dup 24 .one) (.add 120 (.dup 384 .one))))) (.both (.dup 36 (.add 80 (.both (.dup 252 .one) (.add 540 .one)))) (.both (.dup 135 (.add 170 (.dup 270 .one))) (.both (.dup 256 (.dup 384 .one)) (.add 480 (.dup 14 .one))))))))))), (3, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 3 (.add 7 .one)) (.both (.dup 8 (.add 22 .one)) .one))))) (.add 8 (.both (.dup 3 (.add 12 (.dup 11 .one))) (.both (.dup 6 .one) (.add 27 (.dup 9 .one)))))) (.add 53 (.both (.dup 40 (.add 2 (.both (.dup 12 (.add 4 (.dup 68 .one))) (.both (.dup 24 .one) (.add 79 (.dup 25 .one)))))) (.both (.dup 45 (.add 9 (.both (.dup 18 .one) (.add 42 (.dup 39 .one))))) (.both (.dup 5 (.add 16 .one)) (.both (.dup 10 .one) (.add 36 (.both (.dup 30 (.add 72 .one)) .one)))))))) (.add 209 (.both (.both (.dup 180 (.add 15 (.both (.dup 12 (.add 15 .one)) (.both (.dup 24 (.add 75 .one)) (.both (.dup 45 .one) (.add 135 .one)))))) (.both (.dup 64 (.add 6 (.both (.dup 8 .one) (.add 40 (.both (.dup 48 (.add 80 .one)) .one))))) (.both (.dup 35 (.add 105 (.dup 210 .one))) (.dup 168 .one)))) (.add 357 (.both (.dup 192 (.add 9 (.both (.dup 24 (.add 72 .one)) (.both (.dup 48 (.add 384 .one)) .one)))) (.both (.dup 70 (.add 63 (.both (.dup 230 (.add 420 .one)) .one))) (.both (.dup 36 (.add 153 (.dup 540 .one))) (.both (.dup 4 (.add 329 .one)) (.both (.dup 10 (.add 233 .one)) (.both (.dup 33 .one) (.add 73 (.both (.dup 35 .one) (.add 305 (.both (.dup 189 .one) (.add 455 .one))))))))))))))))], addDigits 0x800000820000a48a20800028a20820a0c220804028220288000808028220208008802000000008248020020208244820800200008a4480400800c0048400088080080252a882020400022020804403fdff7fefdfdff5ffdf7ffffffff7fefdffdfffffffbdffdffffffdedfffffffb7fffffdd75df7f7fdf7fffdfdffdffdfffdfddfdffff76f7dd7fffdfffffffffdfffffffd9ffd7ffffff5bb7d7fffefffff7bf7fbff7ff7fffdffff7fffffffdaddf7dfdfffffddfdfffbbfe000000000800020000000800000800020002000800022020000002000820000880000802000020020080002022000020000002000000000822800020800000020802000000020800000020c800000000000000200808000208000200000000020000a20000000000020208000008028000800088000000000040218800068200820800820000001020800008020008a48a20800228220800a0c220a04028220288000908220220208008802028020008268820020200240828800300008a44a0400800c204a400088080080052a800020400022022804c03fdf77d6fdf5ff57ffb7ffffdffb7def5fb7ffdff7db5fdf5fff7ffeddf7ffdfbfdffff59559f7b7dd7f975975b3d9f5fbfd7595d77f574d3dd75d75d5fd75f0ddbdb7df75977d7ddf5d74b37d55d7cdf5975b17dbfd75b3d935977d37d7ff7d9ad577dfdf3f9fdd75d5793dc00000000000000000000000000080000002000002002 9368 0x8020000000000000000000000000008000200008000000000010000200008200000000008001000000004200000000000008000000020000000000000000000008100008000000000000000000000000000000000800008000100000000000000000000200000000000000000200000000000000000000000000020000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000200000000020000000820008000000204000000020000000000028000208200000000000220000800008000000800000000200801020a00808208000000000200200000000024000000000000200000000000000020000008000000000000000200000020000008000200000000000000200008000020000000000008008000000000000000000200000000000000000040000000000000000000000000000800000000a00200000000000000000200000000000200000020000000000000000000000008000008008000000200000020000028200200008820000000000008000020008000008000000000000208000020000200000200000000000040000000008000000020000000200801020200800208000020000000000000000204000000008000200000004200000208a20808020000200008200000020a00200008a0000000000002820c02024000024002820020084002220800020084880400080800020080c02000000522000020004022020004403fff77d7fd77ff577df7ff7fdffb7fe75fff97df75df5ff5dfff7fdefdf7ffff77dfff75975df7f7dd75df7df5f3ddf7fbfd7ddfd77ff76f7fd7ddfdf7ff77fdff7fdfff7db77dffdfdffdbb7df7ffcfffff5bb5fbff7ff3dfb7bfff77f7ff7fdad575dfdfbfffddfdf7fb3fc0200801020200a0024800802000820820484800000420228000802020000020480000022aa60840028860a60a40240000020a6a20808082c028800202020a0d024240208a40020200828b44822228200860a4a80400884806002882c020000025220820200060228a0a86421fdff7fefd7dff5ffdf7ff7fdfff7dffdffddfff7dfbddfdffff7fdfdf7dffff35ffff7dd75df5f7ddf7fffdfddfdffdfffdfddfdffff77f7dd7fffdfffffffffd7fdffffd9fdd7ffffff5bb7dffffffffff7bf5fb7f7ff7dffdffdf7fffffffdaddf5dfdfffffddfddfdb3fe0208829028200880040000020048000a04820208804a222a000802022820020c80000806204024020084806806406000000004a0800a002c00882882200000300c020200000a00020820904000820020860006220820040264028220000008220080a20004020008022a28200008028000800280008000020040010a00000200820800a20000021020800000020000820000008200000000200000804008000000008100000200000000000000000000008808000000000800000100000000000000004000840000808000000000000000000000000008000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL171 : Grid := ⟨4, 1921, 6, (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), [(0, (.both (.both (.dup 5 (.both (.dup 1 (.add 3 .one)) (.dup 44 .one))) (.add 1 (.both (.dup 16 (.both (.dup 14 .one) (.add 110 .one))) (.add 1 (.both (.dup 27 .one) (.add 141 .one)))))) (.add 167 (.both (.dup 248 (.add 32 (.both (.dup 56 .one) (.add 200 .one)))) (.both (.dup 105 (.add 147 (.dup 210 .one))) (.both (.dup 21 .one) (.add 156 (.both (.dup 24 (.add 252 .one)) (.both (.dup 60 .one) (.add 376 .one)))))))))), (3, (.both (.both (.dup 8 (.both (.dup 4 (.add 1 (.both (.dup 2 .one) (.add 18 .one)))) (.both (.dup 6 .one) (.add 26 (.both (.dup 13 .one) (.add 29 (.dup 104 .one))))))) (.add 2 (.both (.dup 42 (.both (.dup 9 (.add 18 .one)) (.both (.dup 14 (.add 67 .one)) (.dup 51 .one)))) (.add 2 (.both (.dup 84 (.add 55 (.both (.dup 32 (.add 48 .one)) .one))) (.both (.dup 30 (.add 100 (.dup 75 .one))) (.dup 76 .one))))))) (.add 239 (.both (.both (.dup 96 (.both (.dup 36 (.add 48 .one)) (.both (.dup 160 (.add 624 .one)) (.dup 432 .one)))) (.add 3 (.both (.dup 27 (.both (.dup 135 .one) (.add 297 (.dup 405 .one)))) (.add 13 (.both (.dup 504 (.add 248 (.both (.dup 84 (.add 252 .one)) (.dup 126 .one)))) (.both (.dup 200 (.add 24 (.dup 800 .one))) (.both (.dup 256 (.dup 640 .one)) (.add 230 (.both (.dup 74 .one) (.add 234 (.both (.dup 90 .one) (.add 495 .one)))))))))))) (.add 1200 (.both (.dup 24 (.add 72 .one)) (.both (.dup 27 (.add 261 .one)) (.both (.dup 172 (.add 180 .one)) .one)))))))), (4, (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 30 (.dup 40 .one)) (.add 13 (.both (.dup 21 (.add 45 .one)) (.both (.dup 84 (.add 90 .one)) .one))))))) (.add 7 (.both (.dup 40 (.both (.dup 2 (.add 6 .one)) (.both (.dup 10 (.add 32 .one)) (.both (.dup 15 (.add 112 .one)) .one)))) (.add 12 (.both (.dup 188 (.add 16 (.both (.dup 12 (.add 64 .one)) (.dup 28 .one)))) (.both (.dup 1 .one) (.add 50 (.both (.dup 14 (.add 186 .one)) (.both (.dup 38 (.add 92 .one)) .one))))))))) (.add 319 (.both (.both (.dup 270 (.add 40 (.both (.dup 18 .one) (.add 45 (.both (.dup 36 (.add 45 .one)) (.dup 135 .one)))))) (.both (.dup 64 (.add 16 (.both (.dup 112 .one) (.add 240 .one)))) (.both (.dup 100 (.dup 280 .one)) (.add 30 (.both (.dup 7 (.add 210 .one)) (.both (.dup 21 (.add 154 .one)) (.both (.dup 32 (.add 418 .one)) (.dup 130 .one)))))))) (.add 520 (.both (.dup 360 (.both (.dup 60 .one) (.add 240 (.both (.dup 63 (.add 72 .one)) .one)))) (.add 24 (.both (.dup 48 (.add 96 (.both (.dup 336 .one) (.add 720 .one)))) (.both (.dup 486 (.both (.dup 84 (.add 186 .one)) .one)) (.add 32 (.both (.dup 27 (.add 49 .one)) (.both (.dup 101 (.add 704 .one)) (.both (.dup 120 (.add 384 .one)) (.dup 224 .one)))))))))))))), (1, (.both (.both (.both (.dup 1 (.both (.dup 6 (.add 2 (.dup 11 .one))) (.both (.dup 4 .one) (.add 26 (.dup 8 .one))))) (.add 6 (.both (.dup 2 (.add 23 .one)) (.both (.dup 9 .one) (.add 18 .one))))) (.add 44 (.both (.dup 6 (.add 5 (.both (.dup 4 .one) (.add 14 (.both (.dup 11 .one) (.add 26 .one)))))) (.both (.dup 9 (.add 18 .one)) .one)))) (.add 99 (.both (.both (.dup 4 (.add 8 (.both (.dup 32 .one) (.add 144 .one)))) (.both (.dup 7 (.add 28 (.dup 40 .one))) (.both (.dup 1 (.add 124 .one)) (.both (.dup 3 (.add 89 .one)) (.both (.dup 12 (.add 50 .one)) .one))))) (.add 180 (.both (.dup 96 (.add 44 (.both (.dup 156 .one) (.add 476 .one)))) (.both (.dup 70 (.dup 98 .one)) (.add 35 (.both (.dup 27 (.add 90 .one)) (.both (.dup 33 (.add 252 .one)) (.both (.dup 150 (.add 210 .one)) (.dup 693 .one))))))))))))], subDigits 0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff711 17280 0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff711000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL156 : Grid := ⟨7, 1497, 1, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 111, 125, 127, 134, 139, 149, 161, 174, 179, 188, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349, 1399, 1439]), [(7, (.dup 891 .one)), (6, (.both (.dup 24 (.both (.both (.dup 3 (.both (.dup 2 .one) (.add 17 (.dup 63 .one)))) (.add 7 (.both (.dup 184 (.both (.dup 8 .one) (.add 64 .one))) (.add 16 (.both (.dup 32 .one) (.add 102 (.dup 174 .one))))))) (.add 575 (.dup 72 .one)))) (.add 1 (.both (.both (.dup 126 (.both (.dup 9 (.add 52 .one)) (.both (.dup 12 .one) (.add 208 (.both (.dup 168 .one) (.add 420 .one)))))) (.add 3 (.both (.dup 50 (.add 15 (.both (.dup 30 .one) (.add 92 (.both (.dup 63 .one) (.add 238 .one)))))) (.both (.dup 64 (.add 315 (.both (.dup 96 (.add 480 .one)) (.dup 128 .one)))) (.both (.dup 525 (.add 10 (.both (.dup 20 .one) (.add 228 .one)))) (.both (.dup 2 (.dup 5 .one)) (.add 4 (.both (.dup 81 (.dup 477 .one)) (.add 135 (.both (.dup 105 (.add 171 .one)) (.both (.dup 110 (.add 556 .one)) .one))))))))))) (.add 1438 .one))))), (0, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 104 (.both (.dup 20 .one) (.add 60 .one)))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 49 (.both (.dup 24 .one) (.add 79 .one)))))) (.both (.dup 27 (.add 26 (.both (.dup 36 .one) (.add 135 .one)))) (.both (.dup 4 .one) (.add 44 (.both (.dup 19 .one) (.add 99 .one))))))) (.add 191 (.both (.dup 96 (.both (.dup 192 (.dup 384 .one)) (.add 32 (.both (.dup 16 .one) (.add 800 (.dup 320 .one)))))) (.add 18 (.both (.dup 648 (.add 114 (.both (.dup 18 (.add 162 .one)) (.both (.dup 36 .one) (.add 243 (.dup 81 .one)))))) (.both (.dup 70 (.both (.dup 168 .one) (.add 350 .one))) (.add 33 (.both (.dup 405 (.add 72 (.both (.dup 90 .one) (.add 225 .one)))) (.both (.dup 200 (.add 397 (.dup 440 .one))) (.both (.dup 4 (.add 9 .one)) (.both (.dup 64 (.add 653 .one)) (.both (.dup 244 (.add 269 .one)) (.dup 1017 .one)))))))))))))), (5, (.both (.both (.both (.dup 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 13 .one))) (.add 4 (.both (.dup 8 (.add 22 .one)) (.both (.dup 17 (.add 58 .one)) .one))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 (.dup 24 .one)))) (.both (.dup 60 (.both (.dup 12 .one) (.add 33 .one))) (.add 78 .one))))) (.add 107 (.both (.dup 216 (.both (.dup 18 (.add 36 (.dup 126 .one))) (.both (.dup 12 .one) (.add 81 .one)))) (.add 20 (.both (.dup 64 (.both (.dup 128 (.dup 256 .one)) (.add 32 .one))) (.add 7 (.both (.dup 40 (.add 5 (.dup 100 .one))) (.both (.dup 7 (.add 425 .one)) (.both (.dup 9 (.add 108 .one)) (.both (.dup 60 (.add 285 .one)) (.both (.dup 75 .one) (.add 180 (.dup 225 .one))))))))))))) (.add 629 (.both (.both (.dup 24 (.add 18 (.dup 192 .one))) (.both (.dup 10 .one) (.add 90 (.both (.dup 36 .one) (.add 90 .one))))) (.add 266 (.both (.dup 12 (.add 64 .one)) (.both (.dup 14 (.add 224 .one)) (.both (.dup 49 .one) (.add 128 (.both (.dup 56 .one) (.add 128 .one)))))))))))], subDigits 0x400000000000000000000000000000000000400000000004000000000100000000000000000400400000080000002 10964 0x4000000000100000000000000000400000000000000001f7dfffffff7fffffffffdfeffffb7fffdffdffffffffffffffdbffffdfffffdfffffff7ffffbfffffbeffffffff7dffffffffffedffffffbfffffbffff9bffffffffefffffbffbfffedfffb7fbffffff7ffefffe000000000022c00001014e001efb7fe05e1dffff7fffdfffbfdbfbfedfffffdfffffff7ffffbfffffbeffffffff7dfffffff7ffedffffffffffffbffbfdbffffffffff9fffbffbfbfedffff6ffffffbffffefbfff7dfffffff7fffffffffdfffffff7fffdffdffffffffffffffdffffffffffffffffffffffffffffffffffffffff7dffffffffffefffffffbfffffbffff9fffffffffefffffffffffffdfffb7fffffffffffefffe002000000080000000002000000080002002000000000000002000000000000000000000000000000000000000082000000000010000000000000400002000000000000000000000002000080000000000010000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000004000000000100000000000000000400400000080000001f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffdffebfffffdfffefffffffffffffffffbffffffffffffffffe082000000080000000002010000480002002000000000000002400002000002000000080000400000410000000082000000000010000000400000400006400000000100000400400012000480400000080010001ffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffefffffffffffffffffbffffffffffffffffe082000000080000000002000000080002002000000000000002000000000000000000000000000000000000000082000000000010000000400000400006000000000100000000000002000480000000000010001ffdfffffff5d3ffffefe91ffe004001f81e0000080002000400404002400002000000080000400000490000000000000000080000000000400000020010400002000004000400404010000000400004080000400002000000022c10001016e101effffe07e1fffff7fffdfffbffffbfefffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffffffffbfffffffffffff9ffffffffbffffffffffffffbffffffbffffdfffffffdd3ffffebe917fe004001f81e0000000000000000400002000002000000080000000000410000000000000000000000000000000000000000400000000000000400400010000000000000000000000000000000000000000000080010000000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000400000000000002000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000004000000000100000000000000000400000000000000001f7ffffffffdd3efffefeb16fe000801fa1e20000800020004020040000000000000000000000000000000000000820000000800100000004000004000020000000000040000000040020000900000040000104000820000000a2c00001416e901fffffe07e2000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL170 : Grid := ⟨11, 1391, 0, (1, [0, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 20, 24, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 80, 83, 95, 99, 104, 107, 111, 125, 127, 134, 143, 149, 159, 161, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295, 1343, 1349]), [(0, (.dup 891 .one)), (11, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (7, (.both (.dup 18 (.add 1 (.both (.dup 9 (.add 1 (.both (.dup 6 .one) (.add 42 .one)))) (.both (.dup 4 (.dup 8 .one)) (.add 40 (.both (.dup 126 (.add 84 (.dup 234 .one))) (.both (.dup 30 (.add 120 .one)) (.dup 48 .one)))))))) (.both (.both (.dup 48 (.add 7 (.both (.dup 8 (.dup 104 .one)) (.add 40 (.both (.dup 32 .one) (.add 192 (.both (.dup 96 .one) (.add 192 .one)))))))) (.both (.dup 35 (.add 4 (.both (.dup 30 .one) (.add 100 (.both (.dup 84 .one) (.add 175 .one)))))) (.both (.dup 77 (.add 3 (.both (.dup 3 .one) (.add 239 .one)))) (.both (.dup 81 (.add 134 (.dup 189 .one))) (.both (.dup 14 .one) (.add 255 (.both (.dup 64 (.add 192 .one)) (.both (.dup 126 (.add 374 .one)) .one)))))))) (.add 895 (.both (.dup 49 .one) (.add 128 (.dup 128 .one))))))), (5, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.both (.dup 10 (.add 14 .one)) .one))) .one))) (.add 44 (.both (.dup 30 (.both (.dup 9 (.dup 51 .one)) (.add 5 (.both (.dup 10 .one) (.add 20 (.dup 50 .one)))))) (.add 3 (.both (.dup 16 (.both (.dup 8 .one) (.add 64 .one))) (.add 15 (.both (.dup 18 .one) (.add 45 (.both (.dup 20 (.add 32 .one)) .one))))))))) (.add 161 (.both (.both (.dup 24 (.add 30 (.both (.dup 8 .one) (.add 64 (.both (.dup 36 (.add 44 .one)) .one))))) (.both (.dup 27 (.both (.dup 63 .one) (.add 126 (.dup 90 .one)))) (.add 13 (.both (.dup 30 (.add 5 (.both (.dup 60 .one) (.add 140 .one)))) (.both (.dup 16 (.add 209 .one)) .one))))) (.add 258 (.both (.dup 84 (.both (.dup 210 (.add 630 .one)) (.dup 252 .one))) (.add 12 (.both (.dup 64 (.add 144 (.both (.dup 96 (.add 224 .one)) .one))) (.both (.dup 420 (.add 48 (.both (.dup 45 .one) (.add 220 .one)))) (.both (.dup 2 (.add 16 .one)) (.both (.dup 7 (.add 128 .one)) (.both (.dup 243 .one) (.add 864 .one)))))))))))))], addDigits 0x8000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000008000000000000000000008000000000000000000000000000000000000000000000000800000000000000000000000000000000008000000008000008000000000000000000000000000000000000000800000000000000000000000000000800000808000008000000000000800000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000008008000000008008000000000000000000008000008008000000800000000000008008008008000008800008000000000008000000000000008800000000000000000000000000000000000000008000800000000000000008000000000000000000800000008000000000800000008000000000000008000000000000800000208000000800000000280000000000800800000800000800000000000000800008000000808000000000000000000808000000800000200000800000808000000008000000000000000000008000000000000000000000a00000200000000800800808000020000008a08000000000820000000000088800000000000000000000000000a00008008000000000000008000800000000008800800800000000000000000008000000080008000808208000000800000800200208200800080800020000000000000000008000000000200000000000000000000000008800000800000800000080200800800800000000200808800a20a00008000800028800a00000800000000000028000000000080000000000008808808800000200000028a800000200000080080800000202800800200808000000200000000000000000800000000800000002000000000800000000000002000020000000002000020000008002890002000a0200220000000280000020000200000000080800200000000200008200028a800002000002002200080002000800200000020002000a02002002800020000820008000802002080802020200802212000800000000000000000a02022082880000000820002200800002000000000c02800030000010220000828200800800000412000020000c00000010c00000000000000200000020020800000800c00020840808e00404800000000c00601410800211820800424430820022000410080000800400400080428080020000c00800800020810200900a00c208148060a0422804800220e00021800c24610021200020480004010001404000820800c00a20820080064a180a082888080088200000220010042200201564400002002002006220002122400440206044000000400403002100500000000060100020000004411080002200017d77455574157527715535554013155515431155551515511415014116550411554535110154575437836555555515415711556531142775f555375200001000014000400620020202000a0020002202820a002000420200200240000010000000000000000000822028222028662a0200a2408002000004000000000040004000000000004000000010400000004000400000000000000400000000400000004000000000000010000400000000000000000000000010000000000000000000010000000014400000400000400050000000004000100004500000000010000000000000000000000001400000004004 576 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL165 : Grid := ⟨13, 1335, 0, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 323, 383, 404, 447, 479, 485, 511, 539, 575, 639, 647, 671, 839, 895, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1279]), [(1, (.dup 550 (.dup 275 .one))), (0, (.both (.dup 715 (.dup 286 (.dup 143 .one))) (.add 572 .one))), (13, (.dup 572 (.dup 286 (.dup 143 .one)))), (3, (.both (.dup 30 (.add 1 (.both (.both (.dup 60 (.add 8 (.both (.dup 5 .one) (.add 20 (.dup 120 .one))))) (.both (.dup 4 (.dup 18 .one)) (.add 3 (.both (.dup 150 (.add 7 (.dup 258 .one))) (.both (.dup 13 .one) (.add 91 (.dup 224 .one))))))) (.add 598 .one)))) (.both (.both (.dup 24 (.both (.dup 80 (.add 3 (.dup 252 .one))) (.both (.dup 2 .one) (.add 55 (.both (.dup 56 (.add 88 .one)) (.dup 424 .one)))))) (.add 6 (.both (.dup 54 (.add 2 (.both (.dup 108 (.add 72 (.dup 243 .one))) (.dup 747 .one)))) (.both (.dup 288 (.add 105 (.both (.dup 36 (.add 140 .one)) (.both (.dup 48 .one) (.add 272 .one))))) (.both (.dup 50 (.add 7 (.dup 161 .one))) (.both (.dup 1 .one) (.add 9 (.both (.dup 5 .one) (.add 112 (.both (.dup 12 .one) (.add 187 .one))))))))))) (.add 1151 .one)))), (10, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 .one)) .one))) (.add 29 (.both (.dup 6 (.both (.dup 20 (.dup 34 .one)) (.add 12 (.both (.dup 12 .one) (.add 33 .one))))) (.add 2 (.both (.dup 8 (.dup 40 .one)) (.add 3 (.both (.dup 10 .one) (.add 28 .one)))))))) (.add 99 (.both (.both (.dup 40 (.both (.dup 7 (.add 28 .one)) (.both (.dup 56 (.add 60 .one)) .one))) (.add 5 (.both (.dup 63 (.add 21 (.both (.dup 18 (.add 36 .one)) .one))) (.both (.dup 7 .one) (.add 105 (.both (.dup 14 .one) (.add 30 .one))))))) (.add 180 (.both (.dup 120 (.both (.dup 20 .one) (.add 125 (.dup 435 .one)))) (.add 35 (.both (.dup 9 (.dup 252 .one)) (.add 5 (.both (.dup 26 (.add 166 .one)) (.both (.dup 30 .one) (.add 112 (.both (.dup 60 (.add 108 .one)) (.both (.dup 96 (.add 240 .one)) (.dup 648 .one)))))))))))))))], subDigits 0x80000080000000080000000000000008402002000000000080080000002080000000000000000000000000000000000000000000800080080000080000000000000100000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000008800000000000000000200000000000000fffffffffffff7fffff7ffffffffffffffffffffffff7bfdffffffffffffffff7ffffffdfffffffffffffffffffffffffffffffffffffffffffff7ffffff7fffff7fffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 9880 0x80000080000000080000000000000000402002000000000080080000002080000000000000000000000000000000000000000000800000080000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000fffffffffffff7fffff7ffffffff7fffffffffffffff7bfdffdffffffffff7ff7ffffffdf7fffffffffffffffffffffffffffffffffffffffffff7fff7ff7fffff7fffffffffffffefffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffdffffffffff7fffffffffff7fffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH167 : Grid := ⟨10, 1628, 0, (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 341, 484, 539, 649, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), [(1, (.both (.dup 66 (.add 33 (.dup 198 .one))) (.both (.dup 495 (.both (.dup 132 .one) (.add 792 .one))) (.add 1023 .one)))), (10, (.both (.dup 66 (.add 33 (.dup 198 .one))) (.both (.dup 495 (.both (.dup 132 .one) (.add 792 .one))) (.add 1023 .one)))), (9, (.both (.dup 50 (.both (.both (.dup 25 .one) (.add 125 .one)) (.add 375 .one))) (.add 200 (.dup 75 .one)))), (0, (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.dup 33 .one)))) (.add 264 .one)) (.add 484 (.both (.dup 55 (.dup 330 .one)) (.add 209 (.both (.dup 88 (.dup 616 .one)) (.add 286 (.both (.dup 44 (.add 66 .one)) .one)))))))), (2, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 4 (.both (.dup 3 .one) (.add 10 (.dup 9 .one)))))) (.add 9 (.both (.dup 2 (.both (.dup 8 .one) (.add 20 .one))) (.add 26 (.dup 4 .one))))) (.add 44 (.both (.dup 80 (.add 3 (.both (.dup 16 .one) (.add 32 (.both (.dup 20 .one) (.add 40 .one)))))) (.both (.dup 15 (.both (.dup 30 .one) (.add 180 .one))) (.add 5 (.both (.dup 22 .one) (.add 46 (.both (.dup 42 (.add 54 .one)) .one)))))))) (.add 287 (.both (.both (.dup 12 .one) (.add 32 (.both (.dup 40 .one) (.add 80 .one)))) (.add 288 .one))))), (7, (.both (.both (.both (.dup 1 (.dup 3 .one)) (.add 7 (.dup 2 .one))) (.add 15 (.both (.dup 4 .one) (.add 9 .one)))) (.add 31 (.both (.both (.dup 8 .one) (.add 18 (.dup 14 .one))) (.add 48 (.both (.dup 20 .one) (.add 48 (.both (.dup 32 .one) (.add 72 .one)))))))))], subDigits 0x17effdffbbb7fffade77efffff3bffffebdffdfff6fffffffb3bffffffdffffffffbff7fffffffdffffffffffffffffffffffffffff 16496 0x2000000000000000000000800002000000000000000000000000000000000000000008000000000000000000100000004000000020080000100000000a000022888000810010c00c8028080a0010040200180200802001008014828060024800120820109c020040860820a8060190150300ca0a8088263c40d832013066201162388621a0141f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH153 : Grid := ⟨9, 1474, 0, (11, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), [(0, (.both (.dup 715 (.both (.dup 286 .one) (.add 429 (.dup 143 .one)))) (.add 143 .one))), (2, (.both (.dup 198 (.add 33 (.dup 66 .one))) (.both (.dup 495 (.dup 132 .one)) (.add 1023 .one)))), (9, (.both (.dup 80 (.add 5 (.both (.both (.dup 30 .one) (.add 70 (.dup 160 .one))) (.add 630 .one)))) (.both (.both (.dup 15 (.both (.dup 10 .one) (.add 40 .one))) (.add 175 (.both (.dup 120 (.add 180 .one)) .one))) (.add 955 (.dup 320 .one))))), (8, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 15 .one))) (.add 1 (.both (.dup 30 (.both (.dup 8 .one) (.add 48 .one))) (.add 23 (.both (.dup 64 (.add 39 (.dup 192 .one))) (.both (.dup 40 (.add 135 .one)) (.dup 75 .one))))))) (.add 399 .one)) (.add 639 (.both (.dup 160 .one) (.add 640 .one))))), (7, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 4 (.both (.dup 9 (.add 10 .one)) .one)))) (.add 7 (.both (.dup 20 (.add 2 (.both (.dup 2 .one) (.add 10 .one)))) .one))) (.add 47 (.both (.dup 80 (.add 32 (.both (.dup 40 .one) (.add 160 (.dup 160 .one))))) (.both (.dup 4 (.add 12 (.dup 36 .one))) (.both (.dup 2 .one) (.add 27 (.both (.dup 42 (.add 75 .one)) (.dup 225 .one)))))))) (.add 599 (.dup 200 .one)))), (5, (.both (.both (.dup 1 (.dup 3 .one)) (.add 7 (.both (.dup 2 .one) (.add 8 (.both (.dup 4 .one) (.add 9 (.dup 7 .one))))))) (.add 39 (.both (.both (.dup 10 .one) (.add 24 (.both (.dup 16 .one) (.add 36 .one)))) (.add 88 (.both (.dup 32 .one) (.add 72 (.both (.dup 56 .one) (.add 120 (.dup 80 .one))))))))))], subDigits 0x2aedeeec50e2a548ec0aa62ba806c0aea8084ebaa629a8caec86aa88c69a86ace87febd6fddedfdd87fcfdd73595f7dd7f71b57fbdd7d597fdd956dfdd759fdf79de571df6795e879dc0f1dc17016d719c2dbb5e72378f5f777df964df75fc7d7df6f7f5f7ff77f6f57df75ffdf7dc7ffdd775defffffffefffeefefefffffffefbfff7fbbef7ebffdbd5f7b9a1d07ffd1d4155535b39a14151d7ef3b755a75fffffd97fffdfffff5fdffdffff77fdffff5f775ddffdde5ff5d07d4f77fbfffffcef77d675fef77cfffbfefb7feef7fc7ff3f765fc6bfdf67dffe7fbfd3fff7ef5f76ddfdbe6df7f7ff77dfff7dff7dedff7df7fddde7d3ddb79f7b79f77f7ffffdfff7ffffdfddfffffff9ef7feffffdfffbdfd7ddcfffdfdff5ffff7fff7fffffff77f7ffffffffffffffffd7fffffffff7f7fff7f77fffffffffffffffffffffffdffffffffffffffffffff7ffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffffdf7ff7ffffffffddf7fffffffffffffffffffffdffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff8 11444 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000480000000000000001000000000000000000018000000000000000000000000000000000000000000000000000000000002000020080600082400010150500606f09450000001001101010100001050051014041040004040000000000000000000000000003704a80000080808888198000088aa0a8c8a239c2a1cbeff9f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH162 : Grid := ⟨10, 1514, 1, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309]), [(3, (.both (.both (.both (.dup 56 (.add 7 (.both (.dup 42 .one) (.add 210 .one)))) (.both (.dup 7 (.add 21 .one)) .one)) (.add 553 .one)) (.add 889 (.dup 224 .one)))), (0, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (9, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (10, (.both (.dup 231 (.both (.dup 77 .one) (.add 154 .one))) (.add 539 (.both (.dup 462 (.add 77 (.both (.dup 77 .one) (.add 231 .one)))) .one)))), (1, (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 30 (.both (.dup 20 (.add 25 .one)) .one)))) (.add 35 (.both (.dup 200 (.both (.dup 80 .one) (.add 240 .one))) (.add 65 (.both (.dup 105 (.dup 210 .one)) (.add 55 (.dup 20 .one))))))) (.add 625 (.both (.both (.dup 10 .one) (.add 90 .one)) (.add 210 (.both (.dup 120 .one) (.add 420 .one)))))))], addDigits 0x8201502180088210c004140800000a04500900a2a8518210402980280104821410020106094100241000a0520840122004302105020842829144014428220022345002011a0801408d104084428a2042024500a80182081480d15c2ac008a01440140400001a020500891422a8028811542b04702900023c418291022801488f042034570a21420b0550250122a8578a714620c438a915a834540a201e0b4138a7042084528ac048210468251582a0548a01002900008c11828046088144224460a81102304508911a2b845a8b1442ac4688e012ab4472a955a28c5588d0522b0568a615e234538a915a2b85582c11c20c468ae14e2b5570a205aabc5128d15e289568ad1442b4468aa05a230552291182811488d1542b4468a8540210512a511a2a05688c1582b8470a914423c4682f5502385728f1562bc558a945a2a0560a415c23d578af31eaac568ac148a34458af55e2ac568ae1168b45708d15a29d16aac15eaa5538a615e03c53aa915a2b9458ad14e2a4d68aa5160945300d11a218560ab14a2a0070ae356ab4571ab552a30452ad51c62d569af258ea1570ad7122b45508d15e2a9548ae152abc4788a15a238562ad10ae85578af15a2b546bab51ea3dd5aa311c2bc5788d55c2855718f156234c78ab5482b0172a735a2b05718b1522b0451a455803c539a5118eb55728c75661c5790f15eca957086754cbd530ad35aab9d4aad15c295d7a8e15c62c560ae55c29cd798f14e625c588f15c0b4519a75562b457a2b1582b04490711e8b4c78ab546210c72af35e23c569af156aa4461ae55e6385582d55e6bd579a774eaac4708935aab1d78a371e61dd7aaf35ae85d68ac15a234d7ba715c6add7aaf75a2bdc798f5566b446bab55c2bdd3987116a905780b75629456ba711e03cd79af112eadd3a2f756a3c569af35c239d71ae55e6bc570ac35e6ad558a535c62c5788d31eeadd70ac35e6bdd72ad35e6ad568af316825d798f14e6bc57a2d55c295549af154ab4c7bab55e6bcc5b2f54ea9cd6bab35eab857a8b65e2bcd79a155ca39d788f756e94571ab75e23dd79a975e63d57baf7526bd5792f310a9d550ab31ee3d538ae15eabd5798e34e63d552ab3546b1d79af15e6a577aaf55a69dc5bad51c2a0d6b8b50e69d57aa655263cd23a975c225d7ae7156aacc71af3528bdd3bad756b2d569a57de8bd451ad5d6e9d57b2d34ec3d77ba7150fbd6788f35efbc57a2d34ea1dd5b8f154e95d7aeb75ee3d759a535c2b9d7b8b754eb4d73af5d229cd5be77586b5d3baf7546b45792f15aa39d5aab71ebbc539a755aba45198d7d66bd553af7deaad769af59e6bd7318d35ae2d7502935cf25d7aaf39efb5c7ae97426bd97bef15e62df78e671e795f73ae5d66bcd4b2f55e6acd4a675deea4c3bed75eeb854bad70ee28f688b5d4ba4d718f75eab956aad74efb5d49c75dcabd77b8b35ae3d673ad542bb1f588f3defb553ae97defbd473cd3061b5b7aef7526bdd5ae135a73d76baf5067ad773c55d2ab445b8d5dc2b0f5bef79ce94d4be774ebac5138b7d6e0c541af7d6aa1d588d71eeb5f78ad75622d55beb346a3df588631eeb4d78a06c6ebd75bef3cefbd55bcb156eadc7aae746fb9f4bef14a631f6bae54e789d7bad5dc288f71eb5deea4b4b8b5dc33df7bc935ea1d573ed55afb9558a771afbd7788b7daebcc7aa975e3a9709af356fad572ab556e9c4632d11eabdf7aae1526bd47a8a5d22bd57be371e6a9d7aaf7565bc57a8f79e20df62a114eaa5f688f55afad53aed75e2bd44bad55eebc779a5712fb5d58aa7422bd53b4171eab9f78a73d8eac47a8d3c6eb57522f50e23dd70ae152ea5d78ac25e69cf0bab74ea05d4987758aad452a975eab4d2aa955423c5588e55ccb05528a756abdd59ad55ee981588755a2bd47aac35a29d573ad45eab157a0c152ebc5328d754eadd7ba350ea25d7a8e746e3557aae45a62c562a715e684c5a8e11eaad462ae1500b85622b15caacd28ad10eebd4488c702eb4c22ab11cab8d7bad15aab85788e75a298548ad14e23dd72aa554e84478a914aa394322b10a2a950a8b6422a4570af552a9446aaf0082b1548ac11088c5788f74228dc0aa531e0bc5682d55883c579a8356abc86aa911c2a8548a81002a8430a275a23804aa701c215d68a9040a14478a4356235d29ab44c2a0d688a10c8a4500a915e03c443a210c2b8948061180b44702844601854a2a51e2805782311428d060a5146210040a900c23491aa20102801388004221c540821422b04582a01808c450a41162004002a1402085408201a020430a40060304002d00221012805148024020010020005480801e0101408011022403080004220000a000a22c5402c1400a8000a201681000020000280008201020a80202 1424 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH168 : Grid := ⟨10, 1599, 0, (11, [0, 11, 22, 33, 44, 55, 77, 99, 121, 165, 187, 209, 253, 341, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), [(10, (.both (.dup 66 (.add 33 (.dup 198 .one))) (.both (.dup 495 (.both (.dup 132 .one) (.add 792 .one))) (.add 1023 .one)))), (1, (.both (.both (.dup 495 (.both (.dup 132 .one) (.add 297 .one))) (.add 33 (.both (.dup 66 .one) (.add 198 .one)))) (.add 1023 .one))), (2, (.both (.dup 25 (.both (.dup 50 .one) (.add 175 .one))) (.add 125 (.both (.dup 300 (.dup 150 .one)) (.add 250 .one))))), (0, (.both (.dup 528 (.add 11 (.both (.dup 154 .one) (.add 506 (.both (.dup 88 (.add 264 .one)) .one))))) (.both (.both (.dup 22 (.both (.dup 33 .one) (.add 77 .one))) (.add 44 (.dup 77 .one))) (.add 814 (.both (.dup 110 (.add 165 .one)) .one))))), (5, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 4 (.both (.dup 9 (.add 10 .one)) .one)))) (.add 7 (.both (.dup 2 .one) (.add 4 (.dup 8 .one))))) (.add 29 (.both (.dup 10 (.both (.dup 20 .one) (.add 120 .one))) (.add 2 (.both (.dup 16 (.dup 32 .one)) (.add 43 (.both (.dup 4 (.add 21 .one)) (.dup 45 .one)))))))) (.add 191 (.both (.dup 8 .one) (.add 128 .one))))), (4, (.both (.both (.both (.dup 1 (.dup 3 .one)) (.add 7 (.dup 2 .one))) (.add 15 (.dup 4 .one))) (.add 24 (.both (.both (.dup 7 .one) (.add 15 (.dup 10 .one))) (.add 39 (.both (.dup 16 .one) (.add 36 (.both (.dup 28 .one) (.add 60 .one)))))))))], subDigits 0x416f8d56d4756f574db87f7ae254bfbd527bf7ddefbf7afcffedffffdfffffffffdfbfffffffffbffffeffffffffffffffffbfffffffffeffffffffdffffffffffffffffdffffdfffffffffffffbfffffffffffffffffffffeffffffffffbfbf7fffdff7bf7fffffffb7ffffffdfffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffff 15164 0x200000000000000000000000000000000000000000000001000000000000000000000000000040001000000000001000200008080000004008002100080200200001200000040a4860388020000a4004000130204c000b00862120869c0388d00561814d26b2614298c8002b642683dc76846c881b89a21f2e0096f5ac327a228170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL168 : Grid := ⟨3, 1555, 3, (0, [0, 1, 2, 3, 6, 8, 9, 11, 13, 15, 17, 19, 20, 23, 26, 27, 29, 34, 35, 39, 41, 44, 53, 55, 59, 62, 63, 71, 79, 80, 89, 95, 104, 107, 111, 125, 134, 143, 159, 161, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343, 1439, 1511, 1535]), [(2, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 .one) (.add 56 (.both (.dup 68 .one) (.add 264 (.dup 96 .one))))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 38 (.both (.dup 11 .one) (.add 90 .one)))))) (.both (.dup 216 (.add 26 (.both (.dup 10 (.add 27 .one)) (.dup 135 .one)))) (.both (.dup 128 (.add 255 (.both (.dup 64 .one) (.add 256 .one)))) (.both (.dup 4 (.dup 79 .one)) (.add 62 (.both (.dup 14 (.add 147 .one)) (.both (.dup 22 (.add 27 .one)) (.both (.dup 88 (.add 497 .one)) .one))))))))) (.add 895 (.both (.dup 128 .one) (.add 184 (.both (.dup 40 .one) (.add 200 .one))))))), (0, (.both (.dup 144 (.add 5 (.both (.both (.dup 8 (.add 10 (.both (.dup 24 (.add 32 .one)) .one))) (.both (.dup 18 (.add 12 (.dup 90 .one))) (.both (.dup 24 (.add 330 .one)) (.both (.dup 31 (.add 75 .one)) (.both (.dup 39 .one) (.add 426 .one)))))) (.add 714 (.both (.dup 36 .one) (.add 288 (.both (.dup 96 (.add 192 .one)) .one))))))) (.both (.both (.dup 5 (.add 1 (.both (.dup 2 (.both (.dup 1 .one) (.add 23 .one))) (.add 13 (.both (.dup 35 (.add 20 (.dup 65 .one))) .one))))) (.both (.dup 30 (.add 11 (.both (.dup 6 (.add 42 .one)) .one))) (.both (.dup 1 (.add 62 .one)) (.both (.dup 7 (.add 13 .one)) (.both (.dup 27 .one) (.add 95 (.dup 32 .one))))))) (.add 143 (.both (.dup 105 (.add 31 (.both (.dup 35 .one) (.add 125 (.both (.dup 120 .one) (.add 267 (.dup 273 .one))))))) (.both (.dup 320 (.add 176 (.both (.dup 128 .one) (.add 480 (.dup 280 .one))))) (.both (.dup 810 (.add 180 (.both (.dup 90 (.add 126 .one)) .one))) (.both (.dup 240 (.dup 666 .one)) (.add 234 (.both (.dup 22 .one) (.add 252 (.both (.dup 25 (.add 45 .one)) (.both (.dup 266 .one) (.add 882 .one)))))))))))))), (3, (.both (.both (.both (.dup 3 (.both (.dup 18 (.add 2 (.both (.dup 2 (.add 4 .one)) (.dup 39 .one)))) (.both (.dup 1 .one) (.add 14 (.both (.dup 9 (.add 57 .one)) (.both (.dup 17 .one) (.add 90 .one))))))) (.add 7 (.both (.dup 6 (.both (.dup 40 (.dup 42 .one)) (.add 56 .one))) (.add 8 (.both (.dup 20 (.both (.dup 4 .one) (.add 64 .one))) (.add 96 .one)))))) (.add 125 (.both (.dup 18 (.both (.dup 12 (.add 24 .one)) (.dup 66 .one))) (.add 2 (.both (.dup 25 (.add 7 (.dup 40 .one))) (.both (.dup 8 (.add 88 .one)) (.both (.dup 12 .one) (.add 61 .one)))))))) (.add 224 (.both (.both (.dup 180 (.both (.dup 18 (.add 27 .one)) (.both (.dup 24 (.add 75 .one)) (.both (.dup 60 (.add 135 .one)) .one)))) (.add 18 (.both (.dup 64 (.add 13 (.both (.dup 48 (.add 80 .one)) (.dup 256 .one)))) (.both (.dup 35 (.add 37 (.dup 245 .one))) (.both (.dup 28 (.add 107 .one)) (.both (.dup 45 .one) (.add 243 (.dup 144 .one)))))))) (.add 415 (.both (.dup 240 (.add 80 (.both (.dup 30 (.add 90 .one)) (.both (.dup 48 .one) (.add 480 (.dup 96 .one)))))) (.both (.dup 32 (.both (.dup 224 .one) (.add 480 .one))) (.add 8 (.both (.dup 297 (.both (.dup 27 .one) (.add 567 .one))) (.add 52 (.both (.dup 20 (.add 560 .one)) (.both (.dup 44 (.add 56 .one)) (.both (.dup 50 (.add 650 .one)) (.both (.dup 200 .one) (.add 434 .one)))))))))))))))], subDigits 0x4000000040000000000004000000000000040000000800000000000040041000000004008004000040840000005000000000000000000200200000000000000208000000008000008000000008008200008b000200000000200000082002008400000000000000000010000200400000002000200000000000000000000000000000000400000000080002080000400400040090018482000840000042042080018082700300200000103ffff7fbffd76ffffffffdfed5400000800020000000000000003003eff2500000000000032dfffff7ffffffbfffffbffbeffffffffbfffdfbffffb7fbffffffbffff48060000a0004000000400000000000004004004080120000020806000004004002000800020020002144000020000400000004000002000024c0000000000000400400008000000400000410410400400040000040080480400040040000b7f9fffb5f6ffe7b7dfbf7bdffffbdfbdb7fbe5b758edcffdedf7fafc000480400089080000002082aabbfff7dffdfbfffffffbfffffcffc1205affffffffdfff8d20000080000004000004104120000002c0002440000400400040040000b7f9ffff5fffbffffdfbffffffffffffdb7fbffbffffdfffffdf7fbfff7ffffbffffdfffdfdffdfffdfbbfff7fffdfbfffffffbffffffffffffbfffffffffffffbfffffdf7ffffffbfffffbffbeffffffffbfffffbff7fbffb7fffdf3ffff48060004a09041848204084000004204240041a482712300212080703ffff7fffff76f7ffffffff7d5544000000000400000004000003003edfe500000000200072dfffffffffffffffffffefffdffffffd7ffffbffffffffffffbfffffff48060000a00040200204000200000000048040040808200008208040008040040008b000200002000014400082002048400000400000000000050000200400000402000208000000400000400410000000040002040080400480002040000f7fdfffb5f6fbedb7dfbf7bfffffbdfbdb7fbe7b758edcffdfdf7f8fc0004d100008908040a000092aebbfff7dffdfb7bfffffbfffffcffc1000afffdffbfffff8d200000008ea810866100403063c2114680000610480010001000000400b7f9ffff5fffbffffffbfffffffffffffbffbffbffffdfffffdf7f9fffffbffbffffffffffdffdffffebbfffffffffbfffffffbffffffffffffbfffffffffffffbfffffff7ffffffbfffffbffbeffffffffbff7ffbff7fbf7bffffffaffff08020004a09041848204084200004204248041a48a712300212080703fffbffffff76f7fffffffffd5544000800020400000004000001003effe500000000200072e 1568 0x2400080000000000000000f7fdfffb5f6fbefb7ffbf7bdffffbdfbfbffbe7b758edcffdfdf7f8fc0804d300008b080608000092afbbfffffffffffffffffffffffeffc1245affffffffffffcd240020808ea810866104507167c25146c000065040041048104204040000000004009041848200084000004204000001808a790300280000303ffffffffffffffffffffffed5400000000000000000000000003003effe500000000000033000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH156 : Grid := ⟨8, 1541, 0, (13, [0, 143, 286, 429, 572, 715]), [(0, (.dup 143 (.both (.dup 286 .one) (.add 572 (.dup 429 .one))))), (6, (.both (.both (.both (.dup 16 (.dup 192 .one)) (.add 32 (.both (.dup 32 .one) (.add 80 .one)))) (.add 352 .one)) (.add 592 (.dup 480 .one)))), (7, (.both (.both (.dup 25 (.both (.dup 50 .one) (.add 175 .one))) (.add 125 (.both (.dup 150 (.dup 300 .one)) (.add 525 .one)))) (.add 875 (.dup 450 .one)))), (5, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 (.dup 675 .one))))) (.add 1431 .one))), (8, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 135 .one))) (.add 9 (.both (.dup 270 (.both (.dup 72 .one) (.add 432 .one))) (.add 207 (.dup 675 .one))))) (.add 1431 .one))), (1, (.both (.both (.both (.dup 11 (.both (.dup 22 .one) (.add 44 (.both (.dup 33 .one) (.add 110 .one))))) (.add 99 (.both (.dup 22 .one) (.add 88 .one)))) (.add 209 (.both (.dup 198 (.add 77 (.both (.dup 22 (.add 33 .one)) (.dup 99 .one)))) (.both (.dup 11 (.add 44 .one)) (.both (.dup 220 .one) (.add 440 .one)))))) (.add 781 (.both (.both (.dup 11 (.add 88 .one)) (.dup 33 .one)) (.add 198 (.both (.dup 44 (.add 66 .one)) (.dup 198 .one)))))))], addDigits 0x94010523893091db1534530d34c04c17dd45869a0418126012eb4f37530be2214936d3cffaf90c2a6d9662c214b2c1041053048ccfbd17d90dfe9b00c5008dfd422e357ffcb03c1ef26304b1fed86b1253e48f4c377507d6d39da7774e75dce911cd8db6db7032f3fcb8ce5ff3d71064692d15fa1939976f3dbe9ef1fa57f1e7217ef77aba5135f19f5e1c2e7da51d0bf2d46f6d693c7ae11e72bfc4659673d3c3f5a121fff79b9ffcc339b6799c37afcbaf2d98fd3beef1e79deaff6377f7551edb96f5f324bffd6c74cb7efdbf8436b7ae5a1b2d3d535ef3dfeefacbfdebff97f84f8fb7c71ff656cfe9a77d265b3bf2f79ff1ff9a5fd3fffcf7f3d0d396fd825dfde7fae17d7dff6ffe7bff7ffffd4db3cd5952f75db3c73ff89bddf7ebff31ffd77919b071ffadc7ceefffdf0fd3de7c769f3fdf9d66db7ddded9eeffcfbde77fdfffddfffbdeb3db5b7ff7e065f7fdf3fcbfe7ef65dafb5fbbf5fff37ede7f7f3de7f5fff3cf42fdeff576f36ff3ffbd39dfff5afb57e5b9dedadb79f5ca3cf57fe8df6dffa79feb5a4bfff73f7ffbc77bfcfb5d7f5f9f7f5bb3fb7fddffcfbfd5ffe6ffefaebdbf3dfbef597ffbf8f997fdfb7f087d6f5db5775f7ee6fdf7bfddf797fbd7ff7ff0df3f6fdf7ffced9fd34ffe5cf67ff5ef3fe7ff35bfaffffbffe7b1ff2dfb4dbbfbcff5cbfbf9fedffcf7fefffffb9ff79bb6a5efff67cf7ff53fffffdffef3ffbef33364e3ff7f8f9ddffffe1fb7fdfcff7f7fbf7bddb6f9fffb5ddff1ffbcfffbdffbbffffbd77f7beffffc4cbefffe7f97fdfddcfb5ffbf77ebffe67dbcfeff7fdffbfff7ff85fbdfeeede6dff7ff7bf3ffffb5f6efdb7bbdb5b5f7efdd79eaffd19edbff5f7bf6d79ffffe7ffff7cee7fdfeb7feff3efef767f7ffbfff9e7fabffcdffffdd7b7e7bf7def2eff7b1f72ffbf6fe14fadebb7e6fbffdddfbef7fbbef2ff7efffffe3be7fdffefff9db3fe69ffcb9eeffdbde7bd7fe7bef4fffe7ffcf737e5bfe9b77f79febd7fbf7fdbffdeffdffbfbf3fcf356dcbdffedf9fffeb7ff7fffffce7ff7db66280c6fef99f3bbffefc3f6ffbf9feffff7ebf8f6df3ffe63bbfb1ff79fef73ff77ffef7cfeed7dffff89979ff7cef2ffbfb99f6bdf6effd2eddcfb79fdfeffbff7bfedfb0bb7ffdddbc5bfef7ff7e7ffff7eeddfbce75b6bebebdf38d3d5ffa33df77eacf3e97b3ffbfcfeffea99c9bbed67bdb65dfd6ecfffff77df36ff57fe9b7bffba7694d7bf28e55fe943e45ef7edf521b5bd37b4df7df89bf7deff4fd05eebddf6dbc23cffafedfff1be614d7fc971ddffd5bcf7edfc97cf1fff4bff9e46d8b7cd36efeb7bd72eb7efb972cf9efafd6fae3bbe6ada87bfd9f630ff57dfaf637fb9c3bebb68c0838fe93b3a667afdf87a8ff4f26ea9fefd719a9bc7fba4767f60fad3ade07bfeb49c6dddcf2fb4fbb232fabeb9da4fb3f222ad7b6fdbbb78739e663fbedfe79e37b5bba15efe7b3a3825c1ebe6cc9e2acf8058b79c6b20752d3b671a7383f0329cef90446d2e214cf99dbfbd0371367d8af2becfbe84c9f862eeb0c3cf6afbf0679af142db8abf8730b0f92cfeaf3afdba84b6b328fc92efa9030e81cbe9fa0abd237f52300e9bb388adea130ee1ab7d32502733b30ead8 3900 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL159 : Grid := ⟨13, 975, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 485, 503, 511, 539, 575, 599, 639, 671, 674, 755, 809, 899]), [(1, (.dup 550 (.dup 275 .one))), (0, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (13, (.both (.dup 572 (.both (.dup 143 .one) (.add 286 .one))) (.add 429 .one))), (9, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 53 (.both (.dup 10 .one) (.add 30 .one)))))) (.add 4 (.both (.dup 24 (.add 11 (.both (.dup 9 (.add 56 .one)) (.dup 16 .one)))) (.both (.dup 17 (.add 23 (.dup 35 .one))) (.both (.dup 8 (.add 22 .one)) .one))))) (.add 107 (.both (.dup 144 (.both (.dup 18 (.dup 378 .one)) (.add 4 (.both (.dup 24 (.add 104 .one)) (.both (.dup 32 .one) (.add 68 .one)))))) (.add 12 (.both (.dup 320 (.add 8 (.both (.dup 32 .one) (.add 64 (.dup 128 .one))))) (.both (.dup 42 (.both (.dup 48 .one) (.add 258 .one))) (.add 15 (.both (.dup 5 .one) (.add 54 (.both (.dup 16 (.add 371 .one)) (.both (.dup 35 (.add 91 .one)) (.both (.dup 54 .one) (.add 216 (.dup 135 .one)))))))))))))) (.add 719 (.both (.dup 48 .one) (.add 252 .one))))), (10, (.both (.both (.both (.dup 3 (.both (.dup 2 (.both (.dup 6 .one) (.add 24 .one))) (.add 1 (.both (.dup 6 (.add 13 .one)) (.dup 30 .one))))) (.add 7 (.both (.dup 2 (.add 6 .one)) (.dup 12 .one)))) (.add 35 (.both (.dup 6 (.both (.dup 2 (.add 12 .one)) (.both (.dup 9 (.add 39 .one)) (.both (.dup 28 .one) (.add 84 .one))))) (.add 4 (.both (.dup 12 (.add 20 (.both (.dup 4 (.add 36 .one)) .one))) (.both (.dup 5 .one) (.add 23 (.both (.dup 17 .one) (.add 42 .one))))))))) (.add 127 (.both (.both (.dup 40 (.both (.dup 5 (.add 7 .one)) (.both (.dup 24 (.add 88 .one)) (.dup 32 .one)))) (.add 16 (.both (.dup 18 (.both (.dup 27 (.add 81 .one)) (.dup 48 .one))) (.add 6 (.both (.dup 12 (.add 138 .one)) (.both (.dup 35 (.add 39 .one)) .one)))))) (.add 187 (.both (.dup 128 (.add 5 (.both (.dup 32 (.add 320 .one)) (.both (.dup 48 (.add 64 .one)) .one)))) (.both (.dup 45 (.both (.dup 75 (.add 90 .one)) (.dup 315 .one))) (.add 35 (.both (.dup 20 (.add 50 .one)) (.both (.dup 28 .one) (.add 154 (.both (.dup 90 (.add 216 .one)) .one))))))))))))], subDigits 0x1000000000000000000000000000000000000000000000000000000c01020000000200000400000000804000000000000000000000010000080000000000000040000000002000010000080001800000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000200000000000008000000000000008000000000000b70f5df1d7fd1fddfd33f5dbf575f9f5dd35fdf3fff75e3d37ffeffff73fafef3fffbbdffbfffff7ef7dbe7fef35f73ff7e7fb2bff7ffbffff7fbfffb6fb3bf3ffeff6eefafe3ffefbfd7fb7ff67fffff6fff7dfdfbd7f7f7ff7f77dfffff08a0000800000000000c80000080000800800080000820020800000000000000000000000000000000000000008008000000000000000000000040004900000000000000000100000000000000000000000000000002000000080002000003fefffffffffdfffffb3ffffff77fbf7ff7ffffffff7d7fdf7ffefffff7ffffffffffffffffffffffffdffffefffff7fffe7fffffffffbffffffbfffb6ffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff7fffffdfdf5fd7fffffffff7fffffffffffefefbfffbffffffffffffffffffffff5ffffffffffeffffffffffffffffffffffffbffeffffffefffffefbff7fffff7fffffffffffffffdf7ffffffff7fffffffc2d0a2062802e0a202c08a240a0a0602224a020c000081c0c002100088c47010c020c420040400081182418010ca0cd0289806d480802480008042806104cc0c001209132521e20b4c0298e9109800080900883021e28a80821808b22841c 6804 0x4100400000000010000000000000000800000000000000000000000000000000000000000000000000000000000000800000000020000000000000000000000001010000040000000000000000000000200000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7fffffffffffffff7f7ffff7ffffffdffdffffffff7fbfffffffffffffefefffffbfffffffffffefffff7fff7dffffffffffefffffffffffffbfffbeffbfffffffffefffff7ffffffdf7f7ffe7fffff7ffffffdf9dffff7ff7ff7ffffff8000000000000000008000000000000020000000000080000000000000000000000000000000000000000000008000000000000000000000000000004100400000000010000080000002080800080000080000002002000080080080000000080000000000000000080000800000000020000000000400000000000001010000040000400000010000080000200000000001000000000000040000000000000000000000000000000000000100000000000000040000000000000000003f6fffffffffdffdf7337fffd777fbd7dd75fd7ffff7d7bdf7ffefffff7defebffbf9fff3bffceb76bfdfe5fef7dff7fffe7ffedffffffffffffbfffb6ffbffbffefd7effe5f7f7efbff57f7df67ffff7fffff7ddf9d6ffffff5d76f7ffff409000000000200208408000200804200000008000000000000010000082000400402000c00031488402012010000080001800020000000000004000410040000000281000a00080000020082000000080000082000010000002201080000d7997551d7e436cd74736540555dd4f04824dd4367d65c2414826cd7d134200d35f681555d040057eb01be0000b58c1020800200800020800000028061000800000200122021220a480018a1100000080000801001a20a00021800322841b2ae6aaae281bc9b28b8c9abfaaa22b0db7db22bc9829a3db6b7f9328aecffff28a29feaaa6ffffa815fe41ffffc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH160 : Grid := ⟨10, 1559, 0, (12, [0, 55, 110, 165, 275, 330, 385, 440, 605, 715]), [(1, (.both (.dup 99 (.both (.dup 297 .one) (.add 594 .one))) (.add 891 (.dup 396 .one)))), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (2, (.both (.both (.dup 110 (.both (.dup 55 .one) (.add 275 (.dup 330 .one)))) (.add 330 (.dup 495 .one))) (.add 1100 (.dup 165 .one)))), (7, (.both (.both (.both (.dup 15 (.dup 90 .one)) (.add 45 .one)) (.add 195 (.dup 30 .one))) (.add 405 (.both (.dup 60 .one) (.add 420 (.dup 120 .one)))))), (4, (.both (.both (.both (.dup 9 (.dup 54 .one)) (.add 27 (.both (.dup 18 (.add 90 .one)) .one))) (.add 243 (.dup 36 .one))) (.add 495 (.both (.dup 72 .one) (.add 504 (.dup 144 .one)))))), (10, (.both (.both (.both (.dup 18 (.add 9 (.both (.dup 27 .one) (.add 54 (.dup 54 .one))))) (.dup 171 .one)) (.add 243 (.both (.dup 27 (.add 36 .one)) (.dup 108 .one)))) (.add 495 (.both (.dup 72 .one) (.add 126 (.dup 90 .one))))))], addDigits 0x4240602a74019c6c473048880441964691a02009520a0a4c90ac6719e8e5096408a0202092e1082058c1460af288994f4a2000bf80204a380091c6049061658412189c6162805307a0ca40f812146d0304d6040120468da42da030b97416018ce6059430482380925c4b8401866a044a5fc09065b1054d52de10e2045212c49b53d9812d924840d98420b76d0096298086e87584c892449934811816901000e2e421deae249557509728aa822df406d2f6011015308bae439024154808d24a89a14842b62d05445bf86e0809c60292cf19e0d8a06e5221cc8320483bc451a6485a80d2218251b762199ea05892168202102521bb4a893ec245a68f192271845651a8c80234a52936d8313c5b22459db865984a4916e743241db85e00280ec906cd834edb2b021bca8c3944acad4547b47a20948e88044b876d0b36fb81c6dc3c2cb906415fdc812702911ea6bb264465481bf7d050be200b24c7192cd876addb58e53b6d0096597236e9a8662038e75386a518f6f3e826f23a2192a455d4e5d2206f7294e382a499cd735b4c9c83a63a886598d14d92d46c11eef98cef11945ab752ebe7e95784e97a629921017be2a3b7a8a17edb02b653fac4837eeacb264890075213efbd2c2f17c2c192e70530cc3238af90b06396546166c0dbc9472b663fa64d64334dee8ea530d613ad7d4805dd31ee320efa030f79aa40b94d273608e80abc88265d5d069b3642a56d5eb92ec95845b61249ae2c75618e495d8599234a693e0938a2cb3de48f252a98ce175a0cb7e44d9776c9a6e831308f3fa4990a441b8ce0103eaa024289e265ba0869d0842b74e49947501184c5208ae37d829965c6834c9d1a44220e22f96437171c8432e226088031f4dcb25091289b044f8208659a26059ca86121d85079e003ad15966cdba6465359d2826b3c084172048c5081ba09659c988db2b45cf680fa8892901bc4f540cb1a79761159142ce9372cbb2099320013d51c10ba60ba4b91936dea4a6cbc6249332c0d2455e70200a46e1b257d50385e906868c248e022410b2d5123e925a4603122dd228699f4c8077640e9a4d1002d9a66482844093020a982e11e54cdb69628b2901902d89966c1144c0a2029ba28405440853241a11311a68099246081369a002e91900489628eb22791025d902206910444b2000b20241120d003a48a9074832248b2e6c0076c0002458a04d930088206c0824551 2660 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH170 : Grid := ⟨8, 1566, 3, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 341, 374, 385, 451, 484, 517, 682, 759, 880, 913, 979, 1045, 1144, 1177, 1221, 1309]), [(1, (.both (.both (.dup 270 (.dup 45 .one)) (.add 135 .one)) (.add 585 (.dup 90 .one)))), (4, (.both (.both (.dup 9 (.both (.dup 27 .one) (.add 54 .one))) (.add 81 (.both (.dup 36 (.both (.dup 54 .one) (.add 162 .one))) (.add 270 .one)))) (.add 621 (.dup 378 .one)))), (2, (.both (.dup 64 (.both (.dup 48 .one) (.add 208 .one))) (.add 16 (.both (.dup 336 (.dup 144 .one)) (.add 16 .one))))), (0, (.both (.dup 168 (.add 14 (.both (.both (.dup 28 (.add 35 .one)) (.dup 147 .one)) (.add 483 .one)))) (.both (.both (.dup 21 (.dup 35 .one)) (.add 7 .one)) (.add 105 (.dup 14 .one))))), (8, (.both (.both (.dup 22 (.dup 44 (.dup 55 .one))) (.add 11 .one)) (.add 869 (.both (.dup 99 (.add 11 (.dup 165 .one))) (.dup 44 (.dup 308 .one)))))), (6, (.both (.both (.both (.dup 10 (.both (.dup 5 (.dup 25 .one)) (.add 55 .one))) (.add 75 .one)) (.add 85 (.both (.dup 90 (.both (.dup 30 .one) (.add 180 (.dup 45 .one)))) (.add 15 (.both (.dup 5 (.add 30 .one)) .one))))) (.add 715 (.both (.dup 120 .one) (.add 225 .one)))))], subDigits 0x1bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 14932 0x800080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH172 : Grid := ⟨10, 1230, 1, (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 187, 209, 253, 264, 286, 319, 341, 385, 429, 484, 517, 539, 583, 649, 693, 781, 814, 869, 979, 1045, 1089]), [(0, (.both (.dup 297 (.dup 99 .one)) (.add 693 (.dup 198 .one)))), (9, (.both (.dup 297 (.dup 99 .one)) (.add 693 (.dup 198 .one)))), (1, (.both (.dup 375 (.both (.dup 50 .one) (.add 200 (.dup 75 .one)))) (.add 25 (.both (.dup 100 (.dup 50 .one)) (.add 850 .one))))), (3, (.both (.dup 12 (.both (.dup 9 .one) (.add 45 .one))) (.add 3 (.both (.dup 90 (.both (.dup 24 .one) (.add 144 .one))) (.add 69 (.dup 117 .one)))))), (10, (.both (.dup 165 (.both (.both (.dup 22 (.dup 99 .one)) (.add 44 (.both (.dup 44 .one) (.add 110 .one)))) (.add 484 (.dup 330 .one)))) (.add 11 (.both (.dup 44 (.both (.dup 22 .one) (.add 330 (.dup 198 .one)))) (.add 418 (.dup 352 (.both (.dup 88 .one) (.add 264 .one)))))))), (8, (.both (.both (.both (.dup 15 (.both (.dup 2 (.dup 9 .one)) (.add 4 (.both (.dup 4 .one) (.add 10 (.both (.dup 30 .one) (.add 60 (.dup 45 .one)))))))) (.add 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 30 (.both (.dup 18 .one) (.add 64 .one))))) (.add 38 (.both (.dup 8 (.dup 32 .one)) (.add 68 (.both (.dup 16 (.add 36 (.dup 56 .one))) (.both (.dup 30 (.add 42 .one)) (.dup 132 .one))))))))) (.add 269 (.dup 18 .one))) (.add 359 (.both (.both (.dup 48 (.add 72 .one)) (.dup 180 .one)) (.add 504 (.dup 36 .one))))))], subDigits 0x7fdff29f3fdb7bffdfe7fcffddf3df7b5bf967fff7f4d7bff5fe7ff77dfdffe7ffff9ff5fe7dcfffffffffdffdff77fdfffffdff5ffff5ffffffffffdffdff7ff7fcffdfe7ffffdffbfffffffffff7ffffffffffffffffffffffffffffdffffdffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7deffffffff8 10808 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000500000000200000202000000080000000080000400400001001000000020200080000240c080210080084020010205820c000a2c06202000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL153 : Grid := ⟨12, 1063, 0, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 575, 599, 639, 647, 674, 699, 755, 767, 799, 839, 863]), [(12, (.dup 572 (.dup 286 (.dup 143 .one)))), (0, (.both (.both (.dup 11 (.both (.dup 44 (.both (.dup 22 .one) (.add 209 .one))) (.add 88 (.both (.dup 55 .one) (.add 286 .one))))) (.add 165 (.both (.dup 22 (.dup 154 .one)) (.add 121 .one)))) (.add 484 (.both (.dup 33 (.both (.dup 99 (.add 297 .one)) (.dup 165 .one))) (.add 55 (.both (.dup 66 (.both (.dup 154 .one) (.add 440 .one))) (.add 44 (.dup 286 .one)))))))), (5, (.both (.both (.dup 40 (.add 1 (.both (.dup 6 (.both (.dup 4 (.add 8 .one)) (.dup 22 .one))) (.add 3 (.both (.dup 35 (.dup 95 .one)) (.add 27 (.both (.dup 3 .one) (.add 96 (.both (.dup 32 .one) (.add 112 .one)))))))))) (.both (.dup 18 (.add 2 (.both (.dup 2 (.add 4 .one)) (.both (.dup 15 .one) (.add 87 (.both (.dup 36 .one) (.add 102 .one))))))) (.both (.dup 174 (.add 5 (.both (.dup 9 .one) (.add 90 .one)))) (.both (.dup 8 (.add 3 (.dup 212 .one))) (.both (.dup 80 (.dup 319 .one)) (.add 27 (.dup 84 .one))))))) (.add 809 .one))), (9, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 24 (.both (.dup 3 .one) (.add 15 (.both (.dup 6 (.add 8 .one)) (.dup 30 .one))))))) (.add 8 (.both (.dup 1 (.add 11 (.both (.dup 15 .one) (.add 43 .one)))) (.both (.dup 6 .one) (.add 23 (.both (.dup 9 (.add 43 .one)) (.both (.dup 13 .one) (.add 28 .one)))))))) (.add 104 (.both (.dup 12 (.add 3 (.both (.dup 18 (.add 42 .one)) (.dup 20 .one)))) (.both (.dup 3 (.add 84 .one)) (.both (.dup 9 (.add 21 .one)) (.both (.dup 15 (.add 55 .one)) (.dup 39 .one))))))) (.add 224 (.dup 90 .one))))], subDigits 0x4004920496db6d34d96da69e4b6dbfedb7ffeff7ffeffffffff7ff7ffffffffffffffffff7fffffffffffffffbfffffffffffffffffffffffffffffffffbbfbbffffffbbd6f9e7d53055b8576fafbff5eff6fdf7fb7d9fff75fffd57ff7f7b7b96de000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffff7fffffffffffffffffffffff7fffffbffb6de000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000040000000000000100000800000000000000000040001044000000000000000100008008004040000800000001000008004004004921ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 6496 0x40049217fffffffffffffefffbffffffbfffefffffeffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbbffffffbbd6f9e7d53055b8576fafbff5eff6fdf7fb7d9fff75fffd57ff7f7b7b96de496db6d34d96da69e4b6dbfedb7ffeff7ffeffffffff7ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbbffffffffd6f9e7d53055b8576fafbffdeff6fdf7fb7d9fff75fffd5fff7f7b7b96dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000000000000000000000000000000000000000000044000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000100000800000000000000000040001044000000000000000100008008004040000800000001000008004004004920c96db6d34d96da79e4f6dbfedf7fffff7ffffffffffffff7ffffffffffffffffff7fffffffffffffffc00000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL169 : Grid := ⟨13, 1141, 0, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 34, 35, 39, 41, 44, 47, 49, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 399, 404, 419, 447, 479, 485, 503, 511, 524, 566, 671, 699, 755, 767, 809, 839]), [(13, (.dup 1001 .one)), (2, (.dup 891 .one)), (11, (.dup 891 .one)), (0, (.dup 572 (.dup 286 (.dup 143 .one)))), (1, (.both (.dup 33 (.both (.both (.dup 66 (.both (.dup 22 .one) (.add 154 .one))) (.add 11 .one)) (.add 264 (.both (.dup 22 .one) (.add 77 (.both (.dup 99 (.add 440 .one)) (.both (.dup 110 .one) (.add 308 .one)))))))) (.add 77 (.both (.dup 66 (.both (.dup 440 (.dup 462 .one)) (.add 616 .one))) (.add 88 (.dup 220 (.both (.dup 44 .one) (.add 704 .one)))))))), (10, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 11 .one))) (.add 24 (.both (.dup 3 .one) (.add 15 (.both (.dup 8 .one) (.add 30 .one))))))) (.add 8 (.both (.dup 11 (.both (.dup 15 .one) (.add 36 .one))) (.add 6 (.both (.dup 1 (.add 48 .one)) (.both (.dup 21 .one) (.add 45 .one))))))) (.add 74 (.both (.dup 60 (.both (.dup 4 (.add 5 .one)) (.both (.dup 8 (.add 25 .one)) (.both (.dup 90 (.add 135 .one)) .one)))) (.add 6 (.both (.dup 9 (.both (.dup 15 .one) (.add 99 (.dup 135 .one)))) (.add 31 (.both (.dup 8 (.add 80 (.dup 88 .one))) (.both (.dup 1 (.add 112 .one)) (.both (.dup 2 (.add 14 .one)) (.both (.dup 50 .one) (.add 131 .one))))))))))) (.add 447 (.both (.both (.dup 21 (.add 56 .one)) .one) (.add 224 (.both (.dup 20 (.add 28 .one)) .one))))))], addDigits 0x8 13816 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000040000000000000000000000000000020000000000000000000004000000000000000000000000080000004000000000000800000000000000000000000000000000000000000000000000040000000000000000000000000002020040000000000000080000000000000000000800000000000000000008000000000000000000000000040000008004000000000800000000000002000000000020200000000022000000000000000000020000000000000004000010000000000000200000000800202080100800600004122200008010000002680110020400a010002202080900200440821002016008018028000082080002408891001094600000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000020000000000000000014060844006101b00400a209c481504849006a04008280540360400940108c028451168002082905400c42887886126208018580ae70221402030618e359d11a728ef44f9bf758e4117a8f17a4fd95b9977c4f89f89f17e69dcd31f562aec97bb475c4f89e93b5760751e19975e6785d11074cebcd68996300a006810500020000080100080420200002004000002020000000002200000010000000010002000000000000000c0000100000000000002000000400a000010100020000000100000020000200000000000000000000000000000010000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL164 : Grid := ⟨4, 1214, 6, (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), [(3, (.both (.dup 5 (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 14 .one))) (.add 4 (.both (.dup 3 (.add 22 .one)) (.dup 35 .one)))) (.add 134 .one))) (.add 11 (.both (.dup 378 (.add 30 (.both (.dup 12 .one) (.add 28 (.both (.dup 18 (.add 38 .one)) (.both (.dup 81 (.add 119 .one)) (.both (.dup 126 (.add 560 .one)) .one))))))) (.both (.dup 640 (.add 68 (.both (.dup 256 (.add 48 (.both (.dup 32 (.add 96 .one)) .one))) .one))) (.both (.dup 16 (.both (.dup 132 .one) (.add 548 .one))) (.add 2 (.both (.dup 729 (.add 67 (.both (.dup 27 (.add 135 .one)) .one))) (.both (.dup 35 (.add 266 .one)) (.both (.dup 49 .one) (.add 98 (.both (.dup 50 .one) (.add 293 (.both (.dup 120 (.add 555 .one)) (.dup 235 .one))))))))))))))), (0, (.both (.dup 2 (.both (.both (.dup 1 (.dup 4 .one)) (.add 11 (.both (.dup 6 .one) (.add 13 .one)))) (.add 69 .one))) (.add 8 (.both (.dup 36 (.both (.dup 19 .one) (.add 180 (.dup 27 .one)))) (.add 12 (.both (.dup 9 (.add 60 (.dup 15 .one))) (.both (.dup 14 (.dup 315 .one)) (.add 11 (.both (.dup 65 (.add 31 (.dup 112 .one))) (.both (.dup 40 (.add 248 .one)) (.dup 48 .one))))))))))), (4, (.both (.both (.dup 5 (.both (.dup 1 (.both (.dup 2 .one) (.add 14 .one))) (.add 4 (.both (.dup 2 (.add 20 .one)) (.both (.dup 10 (.add 30 .one)) (.both (.dup 65 .one) (.add 170 .one))))))) (.add 11 (.both (.dup 16 (.both (.dup 44 .one) (.add 100 (.dup 88 .one)))) (.add 2 (.both (.dup 126 (.both (.dup 21 (.add 49 .one)) (.dup 22 .one))) (.add 4 (.both (.dup 1 (.add 206 .one)) (.both (.dup 3 (.add 87 .one)) (.both (.dup 10 (.add 36 .one)) .one))))))))) (.add 242 (.both (.both (.dup 36 (.add 9 (.both (.dup 54 (.add 198 .one)) (.both (.dup 60 (.add 72 .one)) .one)))) (.both (.dup 80 (.add 13 (.both (.dup 14 .one) (.add 64 (.dup 112 .one))))) (.both (.dup 35 (.add 37 .one)) (.both (.dup 43 (.add 162 .one)) (.dup 282 .one))))) (.add 317 (.both (.dup 72 (.add 16 (.both (.dup 108 (.add 324 .one)) (.dup 192 .one)))) (.both (.dup 160 (.both (.dup 80 .one) (.add 400 .one))) (.add 7 (.both (.dup 189 (.both (.dup 108 .one) (.add 378 .one))) (.add 63 (.both (.dup 28 (.add 42 .one)) (.both (.dup 154 (.add 266 .one)) .one)))))))))))), (1, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.both (.dup 3 (.add 15 .one)) (.dup 6 .one))))) (.add 17 (.both (.dup 2 .one) (.add 17 .one)))) (.add 44 (.both (.dup 2 (.add 9 (.dup 16 .one))) (.both (.dup 1 (.add 18 .one)) (.dup 5 .one))))) (.add 74 (.both (.both (.dup 25 (.both (.dup 5 .one) (.add 60 (.dup 15 .one)))) (.add 6 (.both (.dup 56 (.add 31 (.both (.dup 24 (.add 88 .one)) .one))) (.both (.dup 12 (.add 47 .one)) (.both (.dup 21 (.add 108 .one)) (.dup 81 .one)))))) (.add 240 (.both (.dup 5 (.dup 85 .one)) (.add 35 (.both (.dup 34 .one) (.add 70 .one)))))))))], subDigits 0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff8 11204 0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH159 : Grid := ⟨6, 1370, 0, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309]), [(5, (.both (.both (.dup 128 .one) (.add 256 .one)) (.add 896 .one))), (4, (.both (.both (.dup 50 (.both (.dup 25 .one) (.add 125 .one))) (.add 275 (.dup 100 .one))) (.add 575 (.both (.dup 200 .one) (.add 600 .one))))), (0, (.both (.both (.dup 495 (.both (.dup 132 .one) (.add 297 .one))) (.add 33 (.both (.dup 66 .one) (.add 198 .one)))) (.add 1023 .one))), (6, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 15 .one))) (.add 1 (.both (.dup 30 (.both (.dup 8 .one) (.add 48 .one))) (.add 23 (.both (.dup 64 (.add 39 (.dup 192 .one))) (.both (.dup 40 (.add 135 .one)) (.dup 75 .one))))))) (.add 399 .one)) (.add 639 (.both (.dup 160 .one) (.add 640 .one))))), (2, (.both (.both (.both (.dup 8 (.both (.dup 1 .one) (.add 3 (.both (.dup 4 .one) (.add 20 (.both (.dup 16 .one) (.add 40 (.dup 56 .one)))))))) (.add 2 (.both (.dup 15 (.both (.dup 2 .one) (.add 12 (.dup 30 .one)))) (.add 3 (.both (.dup 64 (.add 74 (.both (.dup 16 .one) (.add 112 (.dup 128 .one))))) (.both (.dup 30 .one) (.add 84 (.both (.dup 48 (.add 150 .one)) (.both (.dup 90 .one) (.add 270 .one)))))))))) (.add 479 (.both (.dup 48 (.add 240 .one)) (.both (.dup 64 (.add 96 .one)) .one)))) (.add 959 (.dup 192 .one)))), (3, (.both (.both (.dup 1 (.dup 3 .one)) (.add 7 (.both (.dup 2 .one) (.add 8 (.both (.dup 4 .one) (.add 9 (.dup 7 .one))))))) (.add 39 (.both (.both (.dup 10 .one) (.add 24 (.both (.dup 16 .one) (.add 36 .one)))) (.add 88 (.both (.dup 32 .one) (.add 72 (.both (.dup 56 .one) (.add 120 .one)))))))))], subDigits 0xa4c28503b204664e280c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000264c001a1108a2a801b08030841a028e30caebbbbfeeaaa8846660aee8fece8aefeaeafee6faa3eaefeeea6feefecff6ffeeefeeffbfffefffeebaeefffeebefefffefbfeffffeefeffeeedfffffeeefffaffbffeffffdfffffffeffffefffffffeffffffffefbebffaefefffeeeffffefffebfbefeffbfffffeffeefebfeefffbfeefeffaffffffeeffeefeefefffffeefeeffffefbffffefefeefaeffefffebfefffaeffefbffffbfffefbfffebfeffeefbfefffffefefeeffaefefefeefefeffefffffeaffefffeffffeeeefffeeffeaafbffffeffeffebbffeefffefabeffffeeffffbfffffffffeffffffffefffffbeeffffbfefffffffffbffffffffffffaffffbfffffaffffffefffffffbffffffafffffbfbfffeffffffbffffffffeffffffefffffffffffffffffffeffffffffefffffffefeffffffeefffffffffeffffeffffaffafefffffffffffffeffffffffafffffefffeffffffaffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffbffbffffffffffeffeffeffeffffffeebfeefeefeffffffffefffffffffffffffeffffefffbffeffbffffffffffffffefffffffffffffffeffefeefffffffffeffffffffffffefffffefffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeffffffefffbfffeffffffffffffffffffffffffffffeeffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffff 7068 0x400000000000000000000000000000000000040000000000000000400000000000000000000000000000400000000000000000000000400000000000000000000000000001000000000000000000000004000400000000000000000000000000000000000000000000000000000040001000040000000000000004000000000044000000000400000000000000000000000000400000000000000000000004000400000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000000000000000000010000040001000040000000000000000000010000000010000000000000000000000000000000000000000000000000000000000110000100000000110100014101001010010000000000000000100010100000000000400000001000000100000000000000005000004000040040000000000110000000040100540001400000100010000001001000000010010001000000004010000010010400000000000000000010000010040404100000000001000040000000000000000000004040000040000000444000400410440044440400004440014040444040044540400404404144050044040401514441115145445554494554444044444455555456d405e3545552555c53546551d275544556565f5d57f551c69fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH169 : Grid := ⟨5, 1633, 0, (8, [0, 11, 22, 33, 44, 55, 66, 187, 781, 869, 1177, 1221, 1375, 1474, 1529]), [(4, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.dup 54 .one)))) (.add 9 (.both (.dup 45 (.dup 297 .one)) (.add 270 (.both (.dup 126 (.add 216 .one)) .one))))) (.add 999 (.dup 252 .one)))), (3, (.both (.both (.dup 48 (.both (.dup 16 .one) (.add 160 .one))) (.add 32 (.dup 240 .one))) (.add 496 .one))), (1, (.both (.both (.dup 36 (.both (.dup 27 .one) (.add 81 (.dup 54 .one)))) (.add 9 (.both (.dup 189 (.add 45 (.dup 252 .one))) .one))) (.add 711 .one))), (0, (.both (.dup 4 (.add 1 (.both (.both (.dup 2 (.dup 10 .one)) (.add 1 .one)) (.add 22 (.dup 8 .one))))) (.both (.both (.dup 8 (.dup 47 .one)) (.add 53 (.both (.dup 16 (.add 42 .one)) (.both (.dup 18 .one) (.add 108 (.both (.dup 36 (.add 126 .one)) (.dup 62 .one))))))) (.add 377 (.both (.dup 126 (.dup 630 .one)) (.add 54 (.both (.dup 216 (.dup 864 .one)) (.add 135 (.both (.dup 84 (.add 105 .one)) (.dup 297 .one)))))))))), (2, (.both (.both (.dup 35 (.both (.dup 7 (.add 14 .one)) (.dup 28 .one))) (.add 7 .one)) (.add 77 (.both (.both (.dup 84 (.both (.dup 21 .one) (.add 42 .one))) (.add 56 .one)) (.add 168 (.dup 28 .one)))))), (5, (.both (.dup 2 (.both (.dup 5 (.dup 1 .one)) (.add 11 (.dup 4 .one)))) (.add 20 (.both (.both (.dup 1 (.add 6 .one)) (.dup 3 .one)) (.add 11 (.both (.dup 4 .one) (.add 10 (.both (.dup 6 .one) (.add 14 .one)))))))))], subDigits 0x3 12636 0x8008000000208000000000001040000000040240240020000000000000040000020000008008000000000040000000200000000001200000020000000028009029000b0080b35fc00000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH154 : Grid := ⟨6, 1324, 3, (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891]), [(4, (.both (.both (.dup 192 (.both (.dup 64 .one) (.add 448 .one))) (.add 128 .one)) (.add 1088 .one))), (0, (.both (.both (.dup 150 (.dup 25 .one)) (.add 75 .one)) (.add 325 (.both (.dup 50 .one) (.add 350 (.dup 100 .one)))))), (5, (.both (.dup 125 (.both (.dup 50 (.dup 25 .one)) (.add 375 .one))) (.add 275 (.both (.dup 600 (.both (.dup 150 .one) (.add 300 .one))) (.add 50 (.dup 350 .one)))))), (6, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 495 (.both (.dup 99 .one) (.add 330 .one))))))), (1, (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.dup 28 .one)))) (.add 28 (.both (.both (.dup 105 (.both (.dup 70 .one) (.add 140 (.dup 245 .one)))) (.add 133 (.dup 182 .one))) (.add 665 (.dup 140 .one)))))), (3, (.both (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 .one))))) (.add 349 (.dup 50 .one))) (.add 559 (.both (.dup 140 .one) (.add 240 .one)))))], addDigits 0xfa4facefddbe12fc6d64ec766eade78727ee8f7e7f6dffffe3e7e7ed7ffbadafff32fff7ffefff8ff7b7fbfff373f9fbbdfd7fda5e7fffdcfdfbffdf7fff3fffdfdffeffffdffffefffff7ffffffffffffefffffff7fefffffffdffff7fffb7ffffffffffffffffff7fffffffffffffefffffff7f7ffdfff9ffdfffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffdfffffeffffffffffffffffffffffffffffffffffffffffffefffffffffffffff7ffffffffffffbffffdfffbffffffffdfffffd7fffefffffffffbfffffffffbfaffdfffbfdfdfffffffbf77f7ffffffffffffffffbf7faffffffbf7e7ef3ffff7fffdfffffffdfff7fdfbf5957f299ef7ab6fafb5fff9efffffefff5f79fdffbfff7fdf4fffefffdf7ffffffff7ffedfffbdfeffdbdffdf6bfaeffdff7f7f6f7fdfbe5bfbdbfffffddf5ffffff7faeffefff7bbdedfffd7afdfaf36dbdffff7f7fdaff7b7feffff5feefdf7bffccfffbfef9dc5f3ffecf8b23feef3f5e7f3d4fbedee6ebfffbdef5ba977edec9fbeecebeb71d1af39ffe99afbdbffe92e7cfbdd7b99cf2 2696 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL162 : Grid := ⟨5, 1188, 0, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 24, 26, 27, 29, 34, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 74, 79, 80, 83, 95, 99, 104, 107, 111, 125, 134, 139, 143, 149, 159, 167, 174, 188, 191, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(0, (.both (.both (.both (.dup 2 (.both (.dup 1 .one) (.add 6 .one))) (.add 34 (.both (.dup 7 .one) (.add 19 (.both (.dup 27 .one) (.add 90 .one)))))) (.add 209 (.both (.dup 36 (.add 114 (.dup 60 .one))) (.both (.dup 5 (.add 105 .one)) (.both (.dup 14 .one) (.add 33 (.both (.dup 37 .one) (.add 162 .one)))))))) (.add 431 (.both (.dup 378 (.both (.dup 54 .one) (.add 135 (.both (.dup 63 .one) (.add 189 .one))))) (.add 80 (.both (.dup 128 (.both (.dup 256 .one) (.add 512 .one))) (.add 28 (.both (.dup 108 (.dup 432 .one)) (.add 132 (.both (.dup 168 .one) (.add 448 .one))))))))))), (5, (.both (.both (.both (.dup 3 (.both (.dup 6 (.add 2 (.dup 12 .one))) (.both (.dup 1 .one) (.add 26 (.dup 5 .one))))) (.add 6 (.both (.dup 8 (.add 1 (.dup 12 .one))) .one))) (.add 35 (.both (.dup 72 (.both (.dup 2 (.add 18 .one)) (.both (.dup 4 .one) (.add 12 (.both (.dup 24 .one) (.add 48 .one)))))) (.add 9 (.both (.dup 3 (.add 144 .one)) (.both (.dup 6 (.add 19 .one)) (.both (.dup 20 (.add 95 .one)) (.dup 36 .one)))))))) (.add 209 (.both (.both (.dup 64 (.add 6 (.both (.dup 8 .one) (.add 40 (.dup 128 .one))))) (.both (.dup 9 (.add 33 (.dup 72 .one))) (.both (.dup 60 (.dup 150 .one)) (.add 30 (.both (.dup 27 (.add 138 .one)) (.both (.dup 96 .one) (.add 240 .one))))))) (.add 276 (.both (.dup 324 (.both (.dup 54 .one) (.add 162 (.dup 108 .one)))) (.add 18 (.both (.dup 448 (.add 8 (.both (.dup 64 .one) (.add 160 .one)))) (.both (.dup 63 (.dup 441 .one)) (.add 126 (.both (.dup 10 .one) (.add 138 (.dup 72 .one))))))))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 4 .one))) (.add 6 .one)) (.add 14 (.both (.dup 6 (.dup 9 .one)) (.add 10 .one)))) (.add 63 (.both (.both (.dup 11 .one) (.add 36 .one)) (.add 104 .one))))), (2, (.both (.both (.both (.dup 1 .one) (.add 2 (.dup 4 .one))) (.add 11 .one)) (.add 29 (.both (.dup 5 .one) (.add 6 .one)))))], subDigits 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000004 5236 0x10000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL160 : Grid := ⟨6, 1190, 2, (0, [0, 1, 2, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 24, 27, 29, 31, 34, 35, 55, 59, 62, 63, 80, 89, 95, 99, 104, 107, 111, 134, 149, 159, 167, 174, 188, 191, 199, 215, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 359, 404, 419, 447, 479, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(6, (.both (.dup 55 (.both (.dup 330 (.add 44 (.both (.dup 110 .one) (.add 715 .one)))) (.both (.dup 22 (.both (.dup 11 .one) (.add 264 .one))) (.add 165 .one)))) (.add 121 (.both (.both (.dup 264 (.both (.dup 66 .one) (.add 132 .one))) (.add 22 (.dup 154 .one))) (.add 462 (.both (.dup 44 (.add 22 (.dup 264 .one))) (.both (.dup 99 .one) (.add 396 (.dup 198 .one))))))))), (4, (.both (.both (.both (.dup 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 13 .one))) (.add 4 (.dup 22 .one)))) (.add 11 (.both (.dup 2 (.add 4 .one)) (.dup 12 .one)))) (.add 31 (.both (.dup 10 (.both (.dup 3 .one) (.add 22 (.dup 16 .one)))) (.add 40 (.both (.dup 40 (.both (.dup 12 (.add 56 .one)) .one)) (.add 88 (.both (.dup 64 (.both (.dup 96 .one) (.add 224 .one))) (.add 80 .one)))))))) (.add 639 .one))), (3, (.both (.both (.dup 5 (.both (.dup 1 (.both (.dup 2 .one) (.add 14 .one))) (.add 4 (.dup 40 .one)))) (.add 11 (.both (.dup 1 (.add 23 .one)) (.both (.dup 6 .one) (.add 13 .one))))) (.add 62 (.both (.both (.dup 5 (.add 7 .one)) .one) (.add 42 .one))))), (0, (.both (.both (.both (.dup 1 (.both (.dup 2 .one) (.add 6 .one))) (.add 4 .one)) (.add 11 (.dup 2 .one))) (.add 19 (.both (.dup 1 (.both (.dup 3 (.add 4 .one)) .one)) (.add 10 (.both (.dup 1 (.add 5 .one)) (.both (.dup 2 .one) (.add 10 (.dup 10 .one)))))))))], subDigits 0x57fffffffffffffffdb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7fc004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003803ffc 5476 0x57fffffffffffffffdb7fffffffffffffffffffffffffffffffffc7fc004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003803ffc0000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL167 : Grid := ⟨3, 1081, 0, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 20, 23, 26, 27, 29, 31, 34, 39, 44, 53, 55, 59, 62, 63, 69, 71, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 143, 159, 161, 167, 179, 188, 191, 209, 223, 239, 242, 255, 269, 279, 287, 314, 319, 335, 359, 383, 404, 419, 431, 447, 485, 503, 511, 539, 559, 566, 629, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079]), [(3, (.both (.dup 18 (.add 1 (.both (.both (.dup 1 (.both (.dup 3 (.add 4 .one)) .one)) (.add 16 (.both (.dup 3 (.add 24 .one)) (.dup 108 .one)))) (.add 430 .one)))) (.both (.both (.dup 112 (.add 15 (.both (.dup 32 (.dup 64 .one)) (.add 40 (.dup 280 .one))))) (.both (.dup 4 (.both (.dup 3 .one) (.add 49 (.dup 202 .one)))) (.add 13 (.both (.dup 5 (.add 56 (.both (.dup 30 .one) (.add 105 .one)))) (.both (.dup 1 .one) (.add 50 (.both (.dup 35 (.add 216 .one)) (.dup 314 .one)))))))) (.add 809 (.dup 198 .one))))), (0, (.both (.dup 4 (.both (.both (.dup 2 (.both (.dup 1 .one) (.add 9 .one))) (.add 19 (.both (.dup 16 .one) (.add 60 (.dup 28 .one))))) (.add 319 .one))) (.add 8 (.both (.both (.dup 72 (.both (.dup 18 (.add 63 .one)) (.both (.dup 39 .one) (.add 234 .one)))) (.add 6 (.both (.dup 64 (.add 49 (.both (.dup 32 .one) (.add 152 .one)))) (.both (.dup 3 (.add 12 (.dup 15 .one))) (.both (.dup 20 .one) (.add 55 (.both (.dup 35 .one) (.add 200 .one)))))))) (.add 327 (.both (.dup 384 (.both (.dup 32 (.add 144 .one)) (.both (.dup 48 .one) (.add 240 (.dup 64 .one))))) (.add 24 (.both (.dup 378 (.add 72 (.both (.dup 63 (.add 135 .one)) .one))) (.both (.dup 18 (.add 126 .one)) (.both (.dup 43 (.add 45 .one)) (.both (.dup 84 (.add 396 .one)) (.dup 612 .one)))))))))))), (2, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 (.dup 14 .one))) .one))) (.add 34 (.both (.dup 20 (.add 1 (.both (.dup 28 (.dup 44 .one)) (.add 4 (.dup 10 .one))))) (.both (.dup 21 (.add 7 (.both (.dup 12 .one) (.add 63 .one)))) (.both (.dup 3 (.add 10 .one)) (.both (.dup 9 (.add 37 .one)) (.dup 77 .one))))))) (.add 134 (.both (.both (.dup 8 (.add 25 (.both (.dup 24 (.add 32 .one)) (.dup 120 .one)))) (.both (.dup 4 (.add 5 (.both (.dup 68 (.add 112 .one)) .one))) (.both (.dup 75 (.both (.dup 15 .one) (.add 105 .one))) (.add 27 (.both (.dup 13 .one) (.add 27 (.dup 81 .one))))))) (.add 201 (.both (.dup 27 (.add 42 (.both (.dup 108 (.add 162 .one)) .one))) (.both (.dup 48 (.both (.dup 64 .one) (.add 336 .one))) (.add 114 (.both (.dup 54 (.dup 126 .one)) (.add 30 (.both (.dup 140 (.add 80 (.dup 196 .one))) (.both (.dup 45 .one) (.add 160 (.dup 128 .one))))))))))))))], subDigits 0x3e800000000000000000000000000555f77fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffdf7bbffffdffffffffc17ff7ffffffff7ffffffffffffffaaa080100000004100000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000004000020844000020400000000000800000004800000004000000000008100000004100000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffff000000020800000020000000000004800000000800000000000000004008100000004100000000000000000000000000000000000000000000000000000000000004000000000020000004000000000004000000000000000000400000000fffffffdf7ffffffdffffffffffffb7ffffffff7ffffffffffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffbffffffffffffffffffbffffffffffbfffffffbbffffffbfffffffffffffffffffbffffffffbffffffffffffefffffffbf 688 0x20000000000000000000000000000000000000000000000ffbfffffffbc00000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH171 : Grid := ⟨10, 1291, 0, (11, [0, 176, 352, 704]), [(0, (.both (.dup 154 (.dup 77 .one)) (.add 308 .one))), (1, (.both (.dup 165 (.add 33 (.dup 99 .one))) .one)), (10, (.both (.dup 330 .one) (.add 594 (.dup 231 .one)))), (3, (.both (.both (.both (.dup 16 .one) (.add 48 .one)) (.add 160 .one)) (.add 352 .one))), (2, (.both (.dup 150 (.both (.dup 50 .one) (.add 125 .one))) (.add 75 .one))), (4, (.both (.both (.both (.dup 3 (.add 5 .one)) .one) (.add 15 (.both (.dup 15 .one) (.add 35 .one)))) (.add 180 (.dup 150 .one))))], addDigits 0x29645224 8624 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH164 : Grid := ⟨7, 1243, 0, (10, [0, 66, 462, 594, 693, 858]), [(3, (.dup 256 .one)), (0, (.dup 231 (.both (.dup 77 .one) (.add 154 .one)))), (1, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.dup 132 .one)))), (7, (.both (.both (.both (.dup 35 .one) (.add 105 .one)) (.add 245 .one)) (.add 525 (.dup 560 .one)))), (4, (.both (.both (.both (.dup 8 (.both (.dup 6 .one) (.add 18 (.both (.dup 12 .one) (.add 36 .one))))) (.add 3 (.both (.dup 2 .one) (.add 9 (.both (.dup 21 .one) (.add 66 .one)))))) (.add 110 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 222 (.both (.both (.dup 40 (.add 56 .one)) .one) (.add 224 .one))))), (2, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.both (.dup 15 .one) (.add 35 (.dup 20 .one))) (.add 105 (.both (.dup 30 .one) (.add 70 .one)))))))], addDigits 0xc08100c0001bc218001204440007129840000000000000000000000000000000000000000000000000000000000000000000000000000000000810240c0c2231100c032035ae9844 8048 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL172 : Grid := ⟨3, 757, 0, (5, [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 17, 26, 27, 31, 34, 39, 41, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 127, 139, 143, 159, 161, 167, 179, 188, 191, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755]), [(3, (.both (.dup 24 (.both (.both (.dup 2 (.dup 3 .one)) (.add 11 (.dup 9 .one))) (.add 55 (.both (.dup 4 .one) (.add 25 .one))))) (.add 1 (.both (.dup 11 (.add 3 (.both (.dup 19 .one) (.add 59 .one)))) (.both (.dup 42 (.add 6 (.both (.dup 16 (.add 46 .one)) .one))) (.both (.dup 313 (.both (.dup 5 .one) (.add 133 .one))) (.add 61 (.both (.dup 32 (.add 161 .one)) (.dup 99 .one))))))))), (0, (.both (.dup 3 (.both (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 5 (.add 25 .one)) (.dup 79 .one)))) (.add 239 .one))) (.add 7 (.both (.both (.dup 2 (.add 6 (.both (.dup 16 (.add 40 .one)) (.dup 146 .one)))) (.both (.dup 32 (.both (.dup 20 .one) (.add 104 .one))) (.add 12 (.both (.dup 54 (.add 16 (.dup 99 .one))) (.both (.dup 25 .one) (.add 148 .one)))))) (.add 244 (.both (.dup 144 (.add 36 (.both (.dup 24 (.add 48 .one)) .one))) (.both (.dup 28 (.dup 168 .one)) (.add 18 (.both (.dup 45 .one) (.add 135 (.both (.dup 55 (.add 107 .one)) .one))))))))))), (2, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 49 (.both (.dup 4 .one) (.add 14 (.both (.dup 9 (.add 11 .one)) .one))))))) (.add 4 (.both (.dup 35 (.both (.dup 17 (.add 23 .one)) .one)) (.add 11 (.both (.dup 2 (.add 9 .one)) (.both (.dup 3 (.add 16 .one)) .one)))))) (.add 95 (.both (.dup 12 (.both (.dup 4 .one) (.add 32 (.both (.dup 18 (.add 22 .one)) (.both (.dup 36 (.add 160 .one)) (.dup 292 .one)))))) (.add 9 (.both (.dup 40 (.add 30 (.both (.dup 25 .one) (.add 81 (.dup 64 .one))))) (.both (.dup 126 (.add 21 (.both (.dup 18 .one) (.add 63 (.dup 35 .one))))) (.both (.dup 5 (.add 295 .one)) (.both (.dup 6 (.add 273 .one)) (.both (.dup 15 (.add 105 .one)) (.both (.dup 87 .one) (.add 343 .one))))))))))) (.add 503 (.both (.both (.dup 7 (.add 56 .one)) (.both (.dup 21 .one) (.add 72 .one))) (.add 136 (.both (.dup 3 (.add 32 .one)) (.dup 8 .one)))))))], 0x3e800000000000000007fffffffffffffffffffffffffffffffddffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc17ffffffffffffffff800000000000000000000000000000002200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH165 : Grid := ⟨4, 213, 0, (8, [0, 99, 154]), [(2, (.both (.dup 25 .one) (.add 50 .one))), (0, (.both (.dup 7 (.both (.dup 14 .one) (.add 28 (.dup 21 .one)))) (.add 63 (.both (.dup 14 .one) (.add 35 .one))))), (3, (.both (.both (.dup 8 (.dup 4 .one)) (.add 16 .one)) (.add 28 (.both (.dup 40 (.dup 20 .one)) (.add 12 .one))))), (4, (.both (.both (.both (.dup 3 (.both (.dup 9 .one) (.add 18 .one))) (.add 27 (.dup 12 .one))) (.add 57 (.both (.dup 9 (.add 15 .one)) .one))) (.add 102 (.both (.dup 15 .one) (.add 45 (.dup 18 .one)))))), (1, (.both (.both (.dup 3 (.dup 9 .one)) (.add 18 (.both (.dup 3 .one) (.add 9 (.dup 12 .one))))) (.add 57 (.both (.dup 15 .one) (.add 24 .one)))))], 0x1018000010000000002098410090ada39003aee30e3bbe704f7ba9396bee6bbff9ea6abf2affdfaeda39b09a0d32c248a05009000000000000000000004040014061810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


-- Each decision is checked separately by the kernel.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem checkedGrids :
    ((((gridL154.ok = true ∧ (gridL171.ok = true ∧ gridL156.ok = true)) ∧ ((gridL170.ok = true ∧ gridL165.ok = true) ∧ (gridH167.ok = true ∧ gridH153.ok = true))) ∧ ((gridH162.ok = true ∧ (gridH168.ok = true ∧ gridL168.ok = true)) ∧ ((gridH156.ok = true ∧ gridL159.ok = true) ∧ (gridH160.ok = true ∧ gridH170.ok = true)))) ∧ (((gridH172.ok = true ∧ (gridL153.ok = true ∧ gridL169.ok = true)) ∧ ((gridL164.ok = true ∧ gridH159.ok = true) ∧ (gridH169.ok = true ∧ gridH154.ok = true))) ∧ ((gridL162.ok = true ∧ (gridL160.ok = true ∧ gridL167.ok = true)) ∧ ((gridH171.ok = true ∧ gridH164.ok = true) ∧ (gridL172.ok = true ∧ gridH165.ok = true))))) := by
  have hL154 : gridL154.ok = true := by decide +kernel
  have hL171 : gridL171.ok = true := by decide +kernel
  have hL156 : gridL156.ok = true := by decide +kernel
  have hL170 : gridL170.ok = true := by decide +kernel
  have hL165 : gridL165.ok = true := by decide +kernel
  have hH167 : gridH167.ok = true := by decide +kernel
  have hH153 : gridH153.ok = true := by decide +kernel
  have hH162 : gridH162.ok = true := by decide +kernel
  have hH168 : gridH168.ok = true := by decide +kernel
  have hL168 : gridL168.ok = true := by decide +kernel
  have hH156 : gridH156.ok = true := by decide +kernel
  have hL159 : gridL159.ok = true := by decide +kernel
  have hH160 : gridH160.ok = true := by decide +kernel
  have hH170 : gridH170.ok = true := by decide +kernel
  have hH172 : gridH172.ok = true := by decide +kernel
  have hL153 : gridL153.ok = true := by decide +kernel
  have hL169 : gridL169.ok = true := by decide +kernel
  have hL164 : gridL164.ok = true := by decide +kernel
  have hH159 : gridH159.ok = true := by decide +kernel
  have hH169 : gridH169.ok = true := by decide +kernel
  have hH154 : gridH154.ok = true := by decide +kernel
  have hL162 : gridL162.ok = true := by decide +kernel
  have hL160 : gridL160.ok = true := by decide +kernel
  have hL167 : gridL167.ok = true := by decide +kernel
  have hH171 : gridH171.ok = true := by decide +kernel
  have hH164 : gridH164.ok = true := by decide +kernel
  have hL172 : gridL172.ok = true := by decide +kernel
  have hH165 : gridH165.ok = true := by decide +kernel
  exact ⟨⟨⟨⟨hL154, ⟨hL171, hL156⟩⟩, ⟨⟨hL170, hL165⟩, ⟨hH167, hH153⟩⟩⟩, ⟨⟨hH162, ⟨hH168, hL168⟩⟩, ⟨⟨hH156, hL159⟩, ⟨hH160, hH170⟩⟩⟩⟩, ⟨⟨⟨hH172, ⟨hL153, hL169⟩⟩, ⟨⟨hL164, hH159⟩, ⟨hH169, hH154⟩⟩⟩, ⟨⟨hL162, ⟨hL160, hL167⟩⟩, ⟨⟨hH171, hH164⟩, ⟨hL172, hH165⟩⟩⟩⟩⟩

theorem doneL154 : gridL154.ok = true := checkedGrids.1.1.1.1
theorem doneL171 : gridL171.ok = true := checkedGrids.1.1.1.2.1
theorem doneL156 : gridL156.ok = true := checkedGrids.1.1.1.2.2
theorem doneL170 : gridL170.ok = true := checkedGrids.1.1.2.1.1
theorem doneL165 : gridL165.ok = true := checkedGrids.1.1.2.1.2
theorem doneH167 : gridH167.ok = true := checkedGrids.1.1.2.2.1
theorem doneH153 : gridH153.ok = true := checkedGrids.1.1.2.2.2
theorem doneH162 : gridH162.ok = true := checkedGrids.1.2.1.1
theorem doneH168 : gridH168.ok = true := checkedGrids.1.2.1.2.1
theorem doneL168 : gridL168.ok = true := checkedGrids.1.2.1.2.2
theorem doneH156 : gridH156.ok = true := checkedGrids.1.2.2.1.1
theorem doneL159 : gridL159.ok = true := checkedGrids.1.2.2.1.2
theorem doneH160 : gridH160.ok = true := checkedGrids.1.2.2.2.1
theorem doneH170 : gridH170.ok = true := checkedGrids.1.2.2.2.2
theorem doneH172 : gridH172.ok = true := checkedGrids.2.1.1.1
theorem doneL153 : gridL153.ok = true := checkedGrids.2.1.1.2.1
theorem doneL169 : gridL169.ok = true := checkedGrids.2.1.1.2.2
theorem doneL164 : gridL164.ok = true := checkedGrids.2.1.2.1.1
theorem doneH159 : gridH159.ok = true := checkedGrids.2.1.2.1.2
theorem doneH169 : gridH169.ok = true := checkedGrids.2.1.2.2.1
theorem doneH154 : gridH154.ok = true := checkedGrids.2.1.2.2.2
theorem doneL162 : gridL162.ok = true := checkedGrids.2.2.1.1
theorem doneL160 : gridL160.ok = true := checkedGrids.2.2.1.2.1
theorem doneL167 : gridL167.ok = true := checkedGrids.2.2.1.2.2
theorem doneH171 : gridH171.ok = true := checkedGrids.2.2.2.1.1
theorem doneH164 : gridH164.ok = true := checkedGrids.2.2.2.1.2
theorem doneL172 : gridL172.ok = true := checkedGrids.2.2.2.2.1
theorem doneH165 : gridH165.ok = true := checkedGrids.2.2.2.2.2

end SunCheck14
end

-- LocalK14R153
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need153 : Fin 14 → ℕ := ![1001, 11, 891, 1, 5120, 27, 1, 7, 27, 5, 1, 891, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base153 : Fin 14 → ℕ := ![108108, 11, 24948, 1, 5120, 756, 1, 756, 756, 3780, 1, 24948, 11264, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels153 : Panels := ⟨1, 756, 1063, [], subDigits 0x2 15840 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x9b492496593492c30d849200904000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1, 2, 3, 4, 6, 8, 9, 11, 14, 15]), (0x400000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1, 2, 4, 8, 9, 11, 12, 13, 15, 16]), (0x40000000000000080020000002000080000080000000400000000000000000000000000000000000000000000000000000000000000000000000220220000000014830c1567d523d448282001080481040241300045000150004040421000, [2, 3, 4, 6, 7, 8, 9, 11, 14, 15]), (0x24b6db69a6cb6d34f25b6dff6dbfff7fbfff7fffffffbffbffffffffffffffffffbfffffbfffffffffdffffffffffffff7ffffbfffffffffffffddfdddffff7ddeb7cf3ea982adc2b37d79ffaf7db5efbf9becfffba7ffeabff9fbdbdcb6f, [2, 3, 4, 8, 9, 11, 14, 15, 17]), (0x2002490, [3, 4, 6, 7, 9, 11, 12, 15, 18]), (0x400000000000000000000000080000400000000000000000020000800000000000000000080004000002020000400000000800000002000000000, [3, 4, 8, 9, 11, 12, 14, 15, 17]), (0x22000000000000000000000004000000000000000000000004000000000000, [4, 5, 7, 8, 9, 11, 12, 13, 15, 16])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs153 :
    Inputs 5443200000 840 196 1296000 531001 1 0 need153 base153 gridL153 gridH153 panels153 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows153 : panels153.ok gridL153.out gridH153.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected153 : Needed14_153 :=
  bands doneL153 doneH153 inputs153 rows153
    (xs := needed14_153) (by decide +kernel)

end SunCheck14
end

-- LocalK14R154
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need154 : Fin 14 → ℕ := ![3575, 11264, 891, 1, 1, 675, 7, 1, 27, 1024, 25, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base154 : Fin 14 → ℕ := ![3575, 11264, 28512, 1, 1, 21600, 6048, 1, 864, 27648, 21600, 28512, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels154 : Panels := ⟨1, 864, 2292150, [], subDigits 0x1 13388 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200a00000002000000000001000020000008020020000800000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2655, 2665, 2667]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2658, 2667]), (0x8000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2659, 2664, 2666]), (0x8000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2654, 2656, 2660, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200, [2653, 2654, 2665, 2666, 2667]), (0x20000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2660, 2665, 2667]), (0x400000000000000000000000040000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2662, 2665]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2655, 2664, 2665, 2667]), (0x20000000800020000000000000000000000020100200000000000000008000000000000000000000200000000000000000000000000000000000100021000020200000000000000000000000000000, [2653, 2655, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2658, 2660, 2662]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2659, 2662, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000, [2653, 2656, 2665, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2657, 2658, 2659, 2661, 2666]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2653, 2658, 2659, 2660, 2662]), (0x1000000000000000120000000000082000000000000008000000000081001000001001001001000000001280002000900020000080000040100008000000000020804000000800021800080000001001800a008000000000000000000008002000a0808, [2654, 2655, 2656, 2657, 2667]), (0x200200000000000000000000800000000220800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000, [2654, 2655, 2657, 2659, 2667]), (0x800000000000800000000000000000008000000000000000000000000, [2654, 2655, 2657, 2661, 2667]), (0x1000000000000000000100800000000002000000000000800000000080000000000000000800000000020000000000100000000000100000000000200002000000100000000000000, [2654, 2655, 2665, 2667, 2668]), (0x8000040008000000000000000000000000000000100000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2657, 2658, 2660]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2657, 2658, 2662]), (0x20000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2659, 2660]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2660, 2661]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2658, 2662, 2667]), (0x100000000000000000000000000000000000000000800020000000000000000000, [2654, 2656, 2661, 2666, 2668]), (0x800000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2662, 2666, 2668]), (0x200000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2663, 2666]), (0x800000000000000000, [2654, 2656, 2663, 2666, 2668]), (0x20000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2664, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2654, 2656, 2665, 2666, 2668]), (0x800000, [2654, 2657, 2659, 2665, 2666, 2667]), (0x800000000000000000000000000000000000000000000800000000000208000000000000000008000000000000800000000000000000000000000000000000000000000000008000000000000000000000000000020000000000008000000000000000000000000000008000, [2654, 2657, 2664, 2666, 2667]), (0x8000000000000000000000000000000000000000, [2654, 2661, 2665, 2666, 2667]), (0x200000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000, [2654, 2662, 2664, 2666, 2667]), (0x800000000000000000000000000200000200000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000008000000000000000000000000000000000000000000000000, [2654, 2664, 2665, 2666, 2667]), (0x8000000000000020000000000000000000000808300009000000000008000000000088200000000200000020000000020100800000000000000001000000000000, [2655, 2656, 2657, 2658, 2667]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [2655, 2656, 2657, 2659, 2667, 2668]), (0x20000000000000000000000000000000000000000000000000000000000000000000000020000000, [2655, 2656, 2657, 2661, 2667]), (0x200001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2656, 2664, 2665, 2667]), (0x200820020000000000000000200000000000000000020000000000200000000000000000000008000008000000000000000000000000000000000000000000000200000, [2655, 2656, 2665, 2667, 2668]), (0x8000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000, [2655, 2657, 2658, 2659, 2667]), (0x200000000000000000000000000000000000000008000000000000000001000000000000000000000000, [2655, 2657, 2659, 2660, 2667]), (0x200000000000000, [2655, 2657, 2659, 2661, 2667]), (0x200000000000000000000000000000000000000000000000000000, [2655, 2657, 2659, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000, [2655, 2657, 2660, 2662, 2665]), (0x8000000000000000000000200000000000000000000000000000000000000000000000000000000000000000, [2655, 2657, 2660, 2666, 2667]), (0x200000000000000000000000000000000000000, [2655, 2657, 2661, 2666, 2667]), (0x7f7ddf5bf5d7fd5df6dffdff7fedf79d7ed65f7dd76d77557ffdff7b75d7ff7cd77ffdd65567d6df75d65d65d64f67d7eff5d6575dfd5d34f75d75d757f5d7c374f65f7dd65d75f77d75d2cdf5575f37d65d6c576df5d6cf64d65d74df5ffdf66b55d77f7cfe7f75d75564f7, [2655, 2657, 2664, 2667]), (0x200000000000000000000000000000000200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2658, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2660, 2664, 2665, 2667]), (0x200000000000000000000, [2655, 2663, 2665, 2667, 2668]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2664, 2665, 2667, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2655, 2665, 2666, 2667, 2668]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2657, 2658, 2661, 2665]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2657, 2660, 2665, 2667]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2658, 2659, 2660, 2664]), (0x8228820000800000000008000000808008000020000000000000000000000000009000800000001000800000000021020100000200000000200000000148800008000008808001100, [2656, 2658, 2665, 2668]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2659, 2660, 2665, 2666, 2668]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2656, 2661, 2664, 2666, 2667]), (0x800008000000000000000000000000000008000000000000000000000200000000000000000000000000000000000000000000, [2656, 2661, 2665, 2666, 2668]), (0x8000000000000000000000000000000000000, [2657, 2658, 2659, 2661, 2662, 2665]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2658, 2662, 2664, 2667]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2660, 2661, 2665]), (0x8000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2660, 2665, 2666]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2657, 2659, 2662, 2663, 2664]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2658, 2662, 2663, 2664, 2667])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs154 :
    Inputs 5443200000 840 295 1296000 1011111 3 2 need154 base154 gridL154 gridH154 panels154 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows154 : panels154.ok gridL154.out gridH154.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected154 : Needed14_154 :=
  bands doneL154 doneH154 inputs154 rows154
    (xs := needed14_154) (by decide +kernel)

end SunCheck14
end

-- LocalK14R156
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need156 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 189, 256, 25, 27, 1, 1, 891, 1925, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base156 : Fin 14 → ℕ := ![96096, 7392, 22275, 1, 1, 6048, 5376, 16800, 6048, 1, 1, 891, 1925, 96096]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels156 : Panels := ⟨1, 672, 4491, [], subDigits 0x2 13300 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 13, 15, 17, 18, 20, 22]), (0xfbefffffffae9f7fff5f48b7f000000fc0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 8, 9, 11, 13, 15, 17, 18, 20, 22]), (0x1160000080a7000f7dbff02f0effffbfffefffdfedfdff6dffffefffffffbffffdfffffdb7fffffffbefffffffbfff6ffffffdfffffdefdf4dffffeffff7cfffdffdfdff6fffdb7dffffdfbfff7dff, [7, 8, 9, 10, 12, 13, 15, 17, 18, 22]), (0x200000000000000000000000040000000000000000000000000000000000010008000001000000000000000000000000000000000000000, [7, 8, 9, 10, 13, 15, 16, 17, 18, 22]), (0x200000040000000, [7, 8, 9, 10, 13, 18, 21, 22, 23]), (0x8000200000000000000000000000200001000001000000040000000000208000000000000000000000000000000000000000200000000000000200200008000000000000000000000, [7, 8, 9, 13, 17, 18, 20, 21, 22]), (0x8000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000200000000000001000000000000000000000000000000000, [7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 22]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 22]), (0x1000000000000000000000000000000000000000000000000000000000000000, [7, 8, 10, 12, 13, 15, 17, 18, 20, 21, 22]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 10, 11, 13, 18, 20, 21, 22, 23]), (0x2000000000080000000000000000200000000000000000, [7, 9, 10, 12, 14, 16, 18, 19, 21, 23]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [7, 9, 11, 16, 18, 19, 20, 21, 22]), (0x200000000000000000000040001000200002000000000000000000000000000000000000000000000040000000000000000000000000000000002000000002000000000000002000000200, [8, 9, 10, 11, 13, 15, 17, 18, 20, 22]), (0x8000000000000000, [8, 9, 10, 12, 13, 15, 17, 18, 20, 22]), (0x1000000000000000001000000040001001000000000000001000000000000000000000000000000000000000041000000000008000000000000200001000000000000000000000001000040000000000008000, [8, 9, 10, 12, 17, 19, 20, 21, 22]), (0x200000000000000000000000000000000000000000000000000000000, [8, 9, 10, 17, 18, 19, 21, 22, 23]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 9, 11, 12, 14, 17, 19, 20, 21, 22])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs156 :
    Inputs 5443200000 840 58 1296000 1562597 3 0 need156 base156 gridL156 gridH156 panels156 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows156 : panels156.ok gridL156.out gridH156.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected156 : Needed14_156 :=
  bands doneL156 doneH156 inputs156 rows156
    (xs := needed14_156) (by decide +kernel)

end SunCheck14
end

-- LocalK14R159
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need159 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base159 : Fin 14 → ℕ := ![143, 275, 24948, 1, 756, 756, 18900, 48384, 756, 1, 1, 155925, 8316, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels159 : Panels := ⟨1, 756, 2071440, [], subDigits 0xffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffc 15036 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000800000000000000040000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2741, 2742, 2744, 2745, 2747, 2748, 2749, 2751]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2742, 2743, 2744, 2746, 2747, 2748, 2749, 2755]), (0x15095551d7e4164d743365405555d0d04824dd4367d6542414806cd75130000935960155190000176a01be0000358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2742, 2744, 2745, 2747, 2748, 2750, 2751, 2753]), (0x401000000000200000400000000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2755]), (0x200000000000000800000000000000000400400000400000408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2740, 2743, 2744, 2745, 2747, 2748, 2750, 2753]), (0xc0000008000080080000000082002080000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000, [2741, 2742, 2743, 2744, 2745, 2747, 2748, 2750]), (0x208020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010000001000001040080000080000000000000000080000000080000000, [2741, 2742, 2743, 2744, 2745, 2747, 2748, 2751]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2742, 2744, 2745, 2747, 2748, 2750]), (0x28668aae281bc93083001abf82222b059551203c98210399637d83282e49cfe28a091eaa22fbcea000fc405fef40736fdf67fded7fffdb7fffffbd7f96ffb7fbffedd7edde5e5d74b3fd4756cf67fff777ff7f6dde1d65ff7de5d74d57be4, [2741, 2742, 2744, 2745, 2747, 2748, 2750, 2751]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008000000000000008000000000000, [2741, 2742, 2744, 2746, 2747, 2748, 2749, 2750, 2754]), (0x200000000000000000000000000000000000000000000000000000000000000080000010000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2751]), (0x10000080000000000000000000000002000010000080001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2749, 2750, 2755]), (0x8000000200000000000000000000000000000000002000000002000800031000400002000000000000000020000000000000000000000000000000000800080000020002000000080000082000010000002200080000, [2741, 2743, 2744, 2745, 2747, 2748, 2750, 2751, 2753]), (0x200000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2750, 2753, 2755]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2744, 2745, 2747, 2748, 2751, 2752, 2753]), (0x800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000008000000000080008000000000000200000000000008000000, [2741, 2743, 2744, 2746, 2747, 2749, 2750, 2751]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2745, 2746, 2747, 2748, 2749, 2750, 2752]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2741, 2743, 2745, 2746, 2747, 2749, 2750, 2752, 2753]), (0x2000000000000000000, [2742, 2743, 2744, 2745, 2746, 2747, 2748, 2749]), (0x8000000000000000000000000000000000000000, [2742, 2743, 2744, 2746, 2747, 2748, 2749, 2750, 2751]), (0x80000000002000000000040000000000000101000004000000000001000008000020000000000100000000000000000000000000000000000000000000000000010000000000000004000000000000000000, [2742, 2743, 2745, 2746, 2748, 2749, 2751]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2742, 2743, 2745, 2747, 2748, 2749, 2750, 2751, 2755]), (0x800000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2752]), (0x2000000000000800000000000000000000000000000000000020000800420000020800000040000010000000000041020800200800020800000028020000800000200022000220a480010a1100000080000801001800a00021000202841b, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2753]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2742, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2755]), (0x200000000000000000000000000000000000000000001000000, [2743, 2744, 2745, 2747, 2748, 2749, 2750, 2751, 2753]), (0x1000000000000000000000000000000000000000000000000000000, [2743, 2744, 2746, 2747, 2749, 2750, 2751, 2756]), (0x800000000000000000000000000000410000000000000000000000000000000000000000000000000200000008000000000, [2743, 2744, 2746, 2747, 2749, 2750, 2752]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2743, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs159 :
    Inputs 5443200000 840 409 1296000 2331959 0 2 need159 base159 gridL159 gridH159 panels159 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows159 : panels159.ok gridL159.out gridH159.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected159 : Needed14_159 :=
  bands doneL159 doneH159 inputs159 rows159
    (xs := needed14_159) (by decide +kernel)

end SunCheck14
end

-- LocalK14R160
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need160 : Fin 14 → ℕ := ![143, 2673, 275, 1, 243, 1, 1792, 2025, 1, 1, 243, 11, 275, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base160 : Fin 14 → ℕ := ![77220, 53460, 29700, 1, 4860, 1, 1792, 8100, 1, 1, 4860, 11, 29700, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels160 : Panels := ⟨1, 540, 3570, [], subDigits 0x4 9696 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffff1ff001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23]), (0xe00ffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000920000000, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23]), (0x15ffffffffffffffff6dfffffff, [7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs160 :
    Inputs 5443200000 840 218 1296000 3767057 3 0 need160 base160 gridL160 gridH160 panels160 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows160 : panels160.ok gridL160.out gridH160.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected160 : Needed14_160 :=
  bands doneL160 doneH160 inputs160 rows160
    (xs := needed14_160) (by decide +kernel)

end SunCheck14
end

-- LocalK14R162
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need162 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 189, 1, 1, 691200, 1, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base162 : Fin 14 → ℕ := ![146432, 2970, 8910, 1350, 1, 1890, 1, 1, 691200, 1, 1, 8910, 20790, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels162 : Panels := ⟨1, 270, 413532, [], subDigits 0x1 16716 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3fffffffc00000000000000000000000000000000000000000000000000000000000, [1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556]), (0x3fc000000000000000000000000000000000000000000000000000000000, [1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556]), (0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1552, 1553, 1554, 1555, 1556, 1557])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs162 :
    Inputs 5443200000 840 352 1296000 5957891 4 1 need162 base162 gridL162 gridH162 panels162 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows162 : panels162.ok gridL162.out gridH162.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected162 : Needed14_162 :=
  bands doneL162 doneH162 inputs162 rows162
    (xs := needed14_162) (by decide +kernel)

end SunCheck14
end

-- LocalK14R164
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need164 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base164 : Fin 14 → ℕ := ![143, 83160, 35640, 5400, 138240, 2160, 1, 1, 37800, 1, 1, 498960, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels164 : Panels := ⟨1, 1080, 6444360, [], addDigits 0xffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffff8 14016 0x0, [(0x8000000000000000000000000000000000000000000000800000800000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5967, 5968, 5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976]), (0x200a00000000000000000000020800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5968, 5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976]), (0xfffffffffffffffffffffffffffdff5fffffffffffffffffffffdf7fffffffffffff7fffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffff7fffff7ffffffffdffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976, 5977])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs164 :
    Inputs 5443200000 840 412 2160000 1605115 0 1 need164 base164 gridL164 gridH164 panels164 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows164 : panels164.ok gridL164.out gridH164.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected164 : Needed14_164 :=
  bands doneL164 doneH164 inputs164 rows164
    (xs := needed14_164) (by decide +kernel)

end SunCheck14
end

-- LocalK14R165
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need165 : Fin 14 → ℕ := ![143, 275, 891, 1, 7, 27, 25, 256, 27, 1, 1, 155925, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base165 : Fin 14 → ℕ := ![143, 275, 114048, 1, 8064, 3456, 28800, 2304, 3456, 1, 1, 155925, 1596672, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels165 : Panels := ⟨1, 1152, 19989504, [], addDigits 0x7ffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000003ffffffc 18068 0x0, [(0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17352, 17353, 17354, 17355, 17357, 17358, 17359, 17362, 17363]), (0x80000000000000000000002000000000080000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17352, 17354, 17355, 17356, 17358, 17359, 17360, 17362, 17363]), (0x80000080000000000000000000000000402000000000000000080000002000000000000000000000000000000000000000000000800000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [17353, 17354, 17355, 17356, 17358, 17359, 17360, 17361, 17363]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000, [17353, 17354, 17357, 17358, 17359, 17360, 17361, 17363]), (0x8800000000000000000000000000000000, [17353, 17355, 17356, 17357, 17358, 17359, 17361, 17362, 17363]), (0xfffffffffffff7fffff7ffffffff7fffffffffffffff7bfdffdffffffffff7ff7ffffffdf7fffffffffffffffffffffffffffffffffffffffffff7fff7ff7fffff7fffffffffffffefffffffffffffffffaffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffffffffffffffffff, [17354, 17355, 17356, 17358, 17359, 17360, 17361, 17362])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs165 :
    Inputs 5443200000 840 409 2160000 2363603 0 4 need165 base165 gridL165 gridH165 panels165 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows165 : panels165.ok gridL165.out gridH165.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected165 : Needed14_165 :=
  bands doneL165 doneH165 inputs165 rows165
    (xs := needed14_165) (by decide +kernel)

end SunCheck14
end

-- LocalK14R167
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need167 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 691200, 1, 1, 27, 1, 175, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base167 : Fin 14 → ℕ := ![3575, 8316, 24948, 756, 1, 691200, 1, 1, 756, 1, 18900, 24948, 8316, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels167 : Panels := ⟨1, 756, 1235092, [], subDigits 0x4 18556 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4000000044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1633, 1635, 1637, 1638]), (0xffbffffdf7bbffffdfbffffffc17fb7fffffffb7fffffffbffffffaaa080000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000, [1634, 1635, 1637, 1639]), (0x3e800000000000000000000000000551f77efffffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffbffffffffffdffffffbfffffffffffbffffffffffffffffffbffffffff, [1634, 1635, 1637, 1640]), (0x20800000020000000000000800000000800000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1634, 1636, 1637, 1638]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1634, 1636, 1637, 1639]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004000000000004000000000000000000400000000, [1634, 1636, 1637, 1640]), (0x100000004100000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000, [1635, 1636, 1638, 1639, 1640]), (0x400000000000000000004000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1635, 1637, 1638, 1639])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs167 :
    Inputs 5443200000 840 235 2160000 5989390 4 1 need167 base167 gridL167 gridH167 panels167 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows167 : panels167.ok gridL167.out gridH167.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected167 : Needed14_167 :=
  bands doneL167 doneH167 inputs167 rows167
    (xs := needed14_167) (by decide +kernel)

end SunCheck14
end

-- LocalK14R168
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need168 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base168 : Fin 14 → ℕ := ![146432, 8316, 24948, 18900, 1, 756, 756, 1, 691200, 1, 1, 24948, 8316, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels168 : Panels := ⟨1, 756, 1215064, [], subDigits 0x2 17904 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1608, 1609, 1610, 1611, 1612, 1614]), (0x8020000a000000000040000000000000400400400002000002080400000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1608, 1609, 1612, 1613, 1616]), (0x2000000000010000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1611, 1613, 1614]), (0x80000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1612, 1617, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1610, 1613, 1617, 1618]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1612, 1613, 1614, 1616]), (0x40000000400000000000000000000000000400000000000000000000000000000000000000000000000000000000000, [1607, 1609, 1612, 1613, 1616, 1619]), (0xb7f9fffb5f6fbe5b7dfbf7bdffffbdfbdb7fbe5b7586dcffd6df7f8fc0000000000000000000000028abbfff7dffdfb7bfffffbfffffcffc1000afffdffbfdfff8d0000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1611, 1614, 1615]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1611, 1615, 1616, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000010000200400000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1612, 1614, 1615, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1610, 1612, 1614, 1616, 1618]), (0x400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1607, 1611, 1612, 1613, 1616, 1617]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1610, 1612, 1614, 1616]), (0x10000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000, [1608, 1609, 1610, 1613, 1614, 1616]), (0x40090010480000840000042040000018082700300200000103f7fb2cbffd74f7f9f5ffdf6d5000000000000000000000000001003edb2500000000000032dbffdf7f7157eb799efbaf8e983daeb93ff7d9afb7fb67b7efbdf2fbff, [1608, 1609, 1610, 1613, 1614, 1617]), (0x80000, [1608, 1609, 1610, 1613, 1617, 1618]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1611, 1613, 1616, 1617]), (0x400000000000000000000000000000000000000000000000000400000000000002000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000, [1608, 1609, 1612, 1613, 1615, 1616]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1608, 1609, 1613, 1614, 1615, 1616]), (0x80000000008000000010000, [1608, 1609, 1613, 1614, 1617, 1619]), (0x2000000000000000000000, [1608, 1610, 1612, 1613, 1614, 1615]), (0x80000000000000000, [1608, 1611, 1612, 1613, 1616, 1617]), (0x800000000000000000000000000000000000000000000005100000000040800000004000000000000000000000000000000000000000000000000000000008ea810866100403043c2114400000210400010001000000400, [1609, 1610, 1611, 1613, 1614, 1617]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000002000000280000000000000000000000000, [1609, 1610, 1611, 1614, 1615, 1617]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1609, 1610, 1611, 1614, 1615, 1618]), (0x2000000000000000000000000000000000000000080000000002000200000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000080002000000, [1609, 1610, 1612, 1613, 1617, 1618]), (0x400000000000000000400000000000000000000000400400000000000000000000000000000, [1609, 1610, 1613, 1614, 1616, 1617]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1609, 1610, 1613, 1614, 1617, 1618]), (0x2000000000000000000000000000000000000010000000000000000000000000000040000000, [1609, 1610, 1614, 1615, 1616, 1617]), (0x40000000000000000000008000000000000400410000000040000040000400400000040000, [1609, 1612, 1613, 1615, 1616, 1619]), (0x80000080000000000000000089000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000, [1610, 1611, 1612, 1614, 1615, 1618]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1610, 1611, 1614, 1615, 1616, 1617]), (0x400000000000000000000, [1610, 1611, 1614, 1615, 1617, 1618]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1610, 1613, 1614, 1616, 1617]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1611, 1612, 1613, 1614, 1615, 1616, 1617])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs168 :
    Inputs 5443200000 840 232 2160000 6352403 4 1 need168 base168 gridL168 gridH168 panels168 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows168 : panels168.ok gridL168.out gridH168.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected168 : Needed14_168 :=
  bands doneL168 doneH168 inputs168 rows168
    (xs := needed14_168) (by decide +kernel)

end SunCheck14
end

-- LocalK14R169
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need169 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 7, 256, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base169 : Fin 14 → ℕ := ![143, 11, 891, 1, 480, 4320, 3360, 3840, 4320, 480, 1, 891, 5280, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels169 : Panels := ⟨1, 480, 3135360, [], subDigits 0x4 19168 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xa000010100020000000100000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000, [6532, 6533]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6532, 6538]), (0x800400000000080000000000000000000000002020000000002200000000000000000002000000000000000400001000000000000020000000, [6533, 6538]), (0x4000000000000000000000000000002004000000000000000000000000000000000000000000000000000000800000000000000000000000004, [6533, 6539]), (0x2000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6540]), (0x10000000000000000000000000000000000000000000000, [6533, 6541]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6547]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6533, 6560]), (0xe359d11a728ef44f9bf758e4117a8f17a4fd95b9977c4f89f89f17e69dcd31f562aec97bb475c4f89e93b5760751e19975e6785d11074cebcd689963, [6534]), (0x14060844006101b00400a209c481504849006a04008280540360400940108c028451168002082905400c42887886126208018580ae70221402030618, [6535]), (0x400000000000000000000000000000000004000000200000000000000000, [6536]), (0x800202080100800600004122200008010000002680110020400a0100022020809002004408210020160080180280000820800024088910010946000, [6537]), (0x8000000000000000000080000000000000000000000000000000000000000000000, [6539, 6540]), (0x2000000000000000000000000000000000000000, [6542, 6553]), (0x2000000000000000080, [6543, 6553]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [6546, 6554])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs169 :
    Inputs 5443200000 840 1 810000 197420 0 4 need169 base169 gridL169 gridH169 panels169 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows169 : panels169.ok gridL169.out gridH169.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected169 : Needed14_169 :=
  bands doneL169 doneH169 inputs169 rows169
    (xs := needed14_169) (by decide +kernel)

end SunCheck14
end

-- LocalK14R170
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need170 : Fin 14 → ℕ := ![3575, 11, 891, 1, 7, 675, 256, 1, 27, 1, 25, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base170 : Fin 14 → ℕ := ![3575, 5280, 891, 1, 3360, 21600, 3840, 1, 4320, 1, 2400, 6237, 5280, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels170 : Panels := ⟨1, 480, 754462, [], subDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 16508 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4100000000000100000000000000000000000100000000000000000000000000000000000000000000000, [1573, 1574]), (0x4000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000001, [1573, 1575]), (0x4000000000000000100000000010000000001000000000000000000004000000000000000000000000400000000000, [1573, 1577]), (0x1000000000000000004000000000000000001040000000000000000000000000000000000000000001000, [1573, 1579]), (0x10001000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000, [1574, 1575]), (0x1000000000000000000000000000000000000100000000000000000000000000000004000000000000000000000000, [1574, 1577]), (0x1000000000000000000000000000000000001000000000000000000000000000000000000000, [1574, 1578]), (0x1080000000000000000080080008000000080000000100000000000000000000000000000000800000800000000002000000000, [1575, 1577]), (0x40000000800080000000000000000000800000000000000800000000000000000000000000002080000000080080000000800000000000, [1575, 1578]), (0x800000000000000000000000000002000800000000000000001000000000800000000000000000000000000000000000001000000020000000000000, [1575, 1579]), (0x800000008000000000000000000000000000000000000000000000000000080000000000000000000000000000, [1575, 1580]), (0x800000000000000000000000000000800000000000000000000000000000000000000080000008808000000000000000, [1575, 1581]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000002000008000000000000, [1575, 1582]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1583]), (0x8000000000000000000000000000000000000000000020008000000000000000000800000, [1575, 1584]), (0x8000000000000000000000000000000, [1575, 1586]), (0x20000000000000000000000, [1575, 1588]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [1575, 1589]), (0x5f5dd1555d055d49dc554d555004c5554550c45555454554450540504595410455514d44405515d50de0d9555555455055c455594c4509dd7d554dd4, [1576]), (0x2000000000800400000000050010000080000000080800084000011000080000000000010040004010000000001000000000000110040000080000, [1577, 1578]), (0x100000000000000000000000800000000000000000010000080080000000000000000000000000000000000000000, [1577, 1579]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1580]), (0x8008000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000, [1577, 1581]), (0x8000, [1577, 1582]), (0x8000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1586]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1577, 1589]), (0x80000000002003000002000001000012000000000000001000000004000001000000000000000000000002000000000200080000080002002, [1578, 1579]), (0x2000000002000008000000000000000000002000080000000800000000000000000000000000000002000000000000000000000000, [1578, 1580]), (0x2000000000000000000000000002000000000000000002000000000000080000000000000000000002000000802000000002000000000000, [1578, 1581]), (0x80000000000000000000000000040000000000000000000000000000000000000000000000000000000000000, [1578, 1582]), (0x2000000, [1578, 1583]), (0x2000000000000000000000000200000000000000000000000000000000000000000000000000, [1578, 1584]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000200020000, [1578, 1586]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000020000000000, [1578, 1588]), (0x200, [1578, 1590]), (0x80000000000000080000002000000000000003000000040000040080000080002000000001040000000001000000001000000000000000, [1579, 1580]), (0x2000000000080000000000000200000000000000000000000000000000, [1579, 1581]), (0x2000000000000000000000000000000000000000000002000000002000000000000008000000000000000000000000000000000000000, [1579, 1582]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1579, 1584]), (0x200000000000, [1579, 1585]), (0x808000008000000000000000000000000000000000008000000000000000000000000000000000008000000000000000040000000000000000, [1580, 1581]), (0x800000000000000000000000000000000000000000000000, [1580, 1582]), (0x2000000000000000000000000000000000000000000000000000000000000002000000002000000000000000000000000002000000000000000, [1580, 1583]), (0x20000000000000000000000000000000000000000000000000, [1580, 1584]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1580, 1588]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1580, 1589]), (0x8000000000000000000000000000000000000000000080000000008000008000000000000000002000000000008000000000000000000000000000, [1581, 1582]), (0x8000000800000000000000000000000000000002000000000000000000000000000000000000000000000000, [1581, 1583]), (0x20000000000000000000000000000000000000000000, [1581, 1584]), (0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1581, 1585]), (0x8000000000000000000000000000000000000, [1581, 1588]), (0x200000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1581, 1589]), (0x8000000000000000200000000808000000000000000000800000000000000000000000000000000, [1582, 1583]), (0x20000000000000000000000000000000000000000000000000000000000000000000, [1582, 1584]), (0x8000000000000000000000000000000000000000000000000, [1582, 1585]), (0x20000000000000000, [1582, 1588]), (0x220000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000, [1583, 1584]), (0x2000000000000200000000000000000000000020000000000000000000000000000000000000000, [1583, 1585]), (0x20200000000000000000000000000800000000002000000000000000000000000000000000000000000000000000000000000, [1583, 1586]), (0x200000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1583, 1587]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1583, 1588]), (0x20000000000000000020000008008000000020000800000000000000000000000000000, [1584, 1585]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1584, 1587]), (0x8000000020000000000000000000020000000000000000000000000, [1584, 1588]), (0x200000000020000000000000200000, [1584, 1590]), (0x20000000000000000000000000200000000000000000000000000000000000000, [1584, 1591]), (0x20000000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000000000000000, [1585, 1586]), (0x8000000000000000000000200000000000000000000000000000000000000000008, [1585, 1587]), (0x200000000000000000000000000000000000002000000000000000000000000000000000000, [1585, 1588]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1585, 1589]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [1585, 1590]), (0x20000000000000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000, [1586, 1587]), (0x20000000000000000000000000000000, [1586, 1589]), (0x200000000000000000000000000000000200000000000000000000000000, [1586, 1590]), (0x20200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1586, 1591]), (0x20000000000000000000000000000000000000000000000000000020000000200000000000000000000000000000000000000000000000000000, [1587, 1588]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1587, 1589]), (0x20, [1587, 1592]), (0x20000000000000000000000000000000000000000000000000000000, [1587, 1594]), (0x200000000000000000000000000000000000, [1589, 1590]), (0x200000000000000000000000000000000000000000000000000000000000000200000000000000, [1589, 1591]), (0x200000000000000000000000000000000000000000000000000000000, [1590, 1592]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [1590, 1593]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1591, 1592]), (0x200000000000000000000000000000000000000000, [1592, 1593]), (0x200000000000000000000000000000000000000000000000, [1592, 1595]), (0x200000000000000000000, [1593, 1595])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs170 :
    Inputs 5443200000 840 10 810000 343947 2 1 need170 base170 gridL170 gridH170 panels170 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows170 : panels170.ok gridL170.out gridH170.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected170 : Needed14_170 :=
  bands doneL170 doneH170 inputs170 rows170
    (xs := needed14_170) (by decide +kernel)

end SunCheck14
end

-- LocalK14R171
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need171 : Fin 14 → ℕ := ![143, 77, 891, 25, 1024, 27, 1, 1, 4725, 1, 1, 891, 11264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base171 : Fin 14 → ℕ := ![143, 266112, 114048, 86400, 27648, 69120, 1, 1, 4725, 1, 1, 1140480, 304128, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels171 : Panels := ⟨1, 3456, 16080768, [], addDigits 0x7ffffffe 13280 0x0, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff868001fffa00000000000000000000000000000000000000000000000000000000000000000000000000000000000008ef, [4654, 4655, 4656, 4657]), (0x797ffe0005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff710, [4655, 4656, 4657, 4658])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs171 :
    Inputs 5443200000 840 412 6480000 5869651 0 1 need171 base171 gridL171 gridH171 panels171 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows171 : panels171.ok gridL171.out gridH171.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected171 : Needed14_171 :=
  bands doneL171 doneH171 inputs171 rows171
    (xs := needed14_171) (by decide +kernel)

end SunCheck14
end

-- LocalK14R172
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need172 : Fin 14 → ℕ := ![146432, 77, 891, 25, 1, 27, 1, 1, 4838400, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base172 : Fin 14 → ℕ := ![146432, 11088, 99792, 25200, 1, 3024, 1, 1, 4838400, 1, 1008, 99792, 11088, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels172 : Panels := ⟨1, 1008, 1242868, [], subDigits 0x4 13120 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc17ffffffffffffffff8000000000000000000000000000000022002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1233, 1234, 1235]), (0x3e800000000000000007fffffffffffffffffffffffffffffffddffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1234, 1235, 1236])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs172 :
    Inputs 5443200000 840 832 6480000 40295941 4 1 need172 base172 gridL172 gridH172 panels172 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows172 : panels172.ok gridL172.out gridH172.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected172 : Needed14_172 :=
  bands doneL172 doneH172 inputs172 rows172
    (xs := needed14_172) (by decide +kernel)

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
theorem item153_0 : Run 14 5443200000 (5443200000/5) 254967337 266522797 :=
  selected153 (needed14_153[0]) (List.getElem_mem _)
theorem item154_0 : Run 14 5443200000 (5443200000/5) 387963015 394898343 :=
  selected154 (needed14_154[0]) (List.getElem_mem _)
theorem item156_0 : Run 14 5443200000 (5443200000/5) 79358789 85668869 :=
  selected156 (needed14_156[0]) (List.getElem_mem _)
theorem item159_0 : Run 14 5443200000 (5443200000/5) 535218863 543764687 :=
  selected159 (needed14_159[0]) (List.getElem_mem _)
theorem item159_1 : Run 14 5443200000 (5443200000/5) 544414091 544476839 :=
  selected159 (needed14_159[1]) (List.getElem_mem _)
theorem item159_2 : Run 14 5443200000 (5443200000/5) 543765443 543785855 :=
  selected159 (needed14_159[2]) (List.getElem_mem _)
theorem item160_0 : Run 14 5443200000 (5443200000/5) 287735237 291531977 :=
  selected160 (needed14_160[0]) (List.getElem_mem _)
theorem item162_0 : Run 14 5443200000 (5443200000/5) 462948281 466663211 :=
  selected162 (needed14_162[0]) (List.getElem_mem _)
theorem item164_0 : Run 14 5443200000 (5443200000/3) 906665635 906796315 :=
  selected164 (needed14_164[0]) (List.getElem_mem _)
theorem item164_1 : Run 14 5443200000 (5443200000/3) 907257475 907293115 :=
  selected164 (needed14_164[1]) (List.getElem_mem _)
theorem item165_0 : Run 14 5443200000 (5443200000/3) 906765395 907078739 :=
  selected165 (needed14_165[0]) (List.getElem_mem _)
theorem item165_1 : Run 14 5443200000 (5443200000/3) 907083347 907123667 :=
  selected165 (needed14_165[1]) (List.getElem_mem _)
theorem item165_2 : Run 14 5443200000 (5443200000/3) 906620243 906652499 :=
  selected165 (needed14_165[2]) (List.getElem_mem _)
theorem item167_0 : Run 14 5443200000 (5443200000/3) 515496778 527619238 :=
  selected167 (needed14_167[0]) (List.getElem_mem _)
theorem item168_0 : Run 14 5443200000 (5443200000/3) 509075879 521008583 :=
  selected168 (needed14_168[0]) (List.getElem_mem _)
theorem item169_0 : Run 14 5443200000 (5443200000/8) 4527260 10209020 :=
  selected169 (needed14_169[0]) (List.getElem_mem _)
theorem item170_0 : Run 14 5443200000 (5443200000/8) 10168107 16368747 :=
  selected170 (needed14_170[0]) (List.getElem_mem _)
theorem item170_1 : Run 14 5443200000 (5443200000/8) 16369227 16537707 :=
  selected170 (needed14_170[1]) (List.getElem_mem _)
theorem item171_0 : Run 14 5443200000 (5443200000/1) 2721528787 2721632467 :=
  selected171 (needed14_171[0]) (List.getElem_mem _)
theorem item172_0 : Run 14 5443200000 (5443200000/1) 5434015669 5444882917 :=
  selected172 (needed14_172[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  exact ⟨⟨⟨⟨orient (d := 5) item153_0 (by decide),orient (d := 5) item154_0 (by decide)⟩,⟨orient (d := 5) item156_0 (by decide),⟨orient (d := 5) item159_0 (by decide),orient (d := 5) item159_1 (by decide)⟩⟩⟩,⟨⟨orient (d := 5) item159_2 (by decide),orient (d := 5) item160_0 (by decide)⟩,⟨orient (d := 5) item162_0 (by decide),⟨orient (d := 3) item164_0 (by decide),orient (d := 3) item164_1 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 3) item165_0 (by decide),orient (d := 3) item165_1 (by decide)⟩,⟨orient (d := 3) item165_2 (by decide),⟨orient (d := 3) item167_0 (by decide),orient (d := 3) item168_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 8) item169_0 (by decide),orient (d := 8) item170_0 (by decide)⟩,⟨orient (d := 8) item170_1 (by decide),⟨orient (d := 1) item171_0 (by decide),orient (d := 1) item172_0 (by decide)⟩⟩⟩⟩⟩
