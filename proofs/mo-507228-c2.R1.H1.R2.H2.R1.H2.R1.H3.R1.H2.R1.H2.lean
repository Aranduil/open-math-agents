import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1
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

def needed14_62 : List (ℕ × ℕ) := [(2485484,11639024)]

def Needed14_62 : Prop := Band 14 5443200000 840 376 1080000 needed14_62

def needed14_63 : List (ℕ × ℕ) := [(2926903,11377903)]

def Needed14_63 : Prop := Band 14 5443200000 840 161 1080000 needed14_63

def needed14_64 : List (ℕ × ℕ) := [(3064512,9078528)]

def Needed14_64 : Prop := Band 14 5443200000 840 88 1080000 needed14_64

def needed14_65 : List (ℕ × ℕ) := [(7030077,10328829)]

def Needed14_65 : Prop := Band 14 5443200000 840 403 1080000 needed14_65

def needed14_66 : List (ℕ × ℕ) := [(4281262,11700862)]

def Needed14_66 : Prop := Band 14 5443200000 840 259 1080000 needed14_66

def needed14_67 : List (ℕ × ℕ) := [(3444430,10337854)]

def Needed14_67 : Prop := Band 14 5443200000 840 139 1080000 needed14_67

def needed14_68 : List (ℕ × ℕ) := [(3682108,9177580), (9178012,9488620), (9495964,9661420), (9843292,9962092), (9661852,9727084), (9763804,9814348), (9727516,9754300)]

def Needed14_68 : Prop := Band 14 5443200000 840 19 1080000 needed14_68

def needed14_69 : List (ℕ × ℕ) := [(3720102,9569814)]

def Needed14_69 : Prop := Band 14 5443200000 840 283 1080000 needed14_69

def needed14_72 : List (ℕ × ℕ) := [(3399221,9709013), (3336581,3398357), (3128789,3146933)]

def Needed14_72 : Prop := Band 14 5443200000 840 208 1080000 needed14_72

def needed14_74 : List (ℕ × ℕ) := [(5311269,11462085)]

def Needed14_74 : Prop := Band 14 5443200000 840 331 1080000 needed14_74

def needed14_76 : List (ℕ × ℕ) := [(3396457,9622873)]

def Needed14_76 : Prop := Band 14 5443200000 840 163 1080000 needed14_76

def needed14_77 : List (ℕ × ℕ) := [(7005771,7020747), (7325259,7337547)]

def Needed14_77 : Prop := Band 14 5443200000 840 21 1080000 needed14_77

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
def gridH67 : Grid := ⟨9, 1818, 0, (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639, 1749]), [(5, (.both (.dup 256 .one) (.add 384 .one))), (2, (.both (.both (.dup 132 (.both (.dup 99 .one) (.add 297 (.dup 198 .one)))) (.add 33 (.dup 165 .one))) (.add 792 (.both (.dup 231 (.dup 99 .one)) (.add 495 (.dup 330 .one)))))), (0, (.both (.dup 858 (.both (.dup 286 (.dup 143 .one)) (.add 715 .one))) (.add 572 .one))), (6, (.both (.dup 200 (.add 75 (.both (.both (.dup 50 .one) (.add 100 .one)) (.add 1100 .one)))) (.both (.dup 525 (.add 50 (.both (.dup 100 .one) (.add 450 .one)))) (.dup 25 .one)))), (8, (.both (.both (.both (.dup 28 (.both (.dup 21 .one) (.add 105 .one))) (.add 7 (.both (.dup 210 (.both (.dup 56 .one) (.add 336 .one))) (.add 161 (.dup 273 .one))))) (.add 693 .one)) (.add 1113 (.dup 280 .one)))), (9, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 63 .one)))) (.add 4 (.both (.dup 28 (.add 23 (.both (.dup 3 (.add 4 .one)) .one))) (.both (.dup 5 (.add 35 .one)) (.both (.dup 11 .one) (.add 67 .one)))))) (.add 79 (.both (.dup 336 (.add 4 (.both (.dup 16 (.add 140 .one)) (.both (.dup 24 (.add 60 .one)) (.both (.dup 28 .one) (.add 252 .one)))))) (.both (.dup 30 (.add 10 (.both (.dup 6 .one) (.add 90 .one)))) (.both (.dup 32 (.add 80 (.dup 128 .one))) (.both (.dup 35 (.add 25 (.dup 175 .one))) (.both (.dup 90 (.add 550 .one)) (.both (.dup 108 (.add 172 .one)) .one)))))))) (.add 839 (.both (.both (.dup 48 (.add 120 .one)) .one) (.add 280 (.both (.dup 84 (.add 140 .one)) .one))))))], addDigits 0x20400000000010004004000000000000000000000000000000000000000080020400000000000810000800000000000000000000000000000000000000000000000000000004002020800002000820000000000000000080082080000000082000020800102c020000209040800000000000001040004021000000000008200000000a00220020008008228340808a0400082002400810106002810c208800000a08000020008020008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020620a28b2a12eb2c8209e7b3ba28028a20a28ba426a82e3b9b6c9aca259e826bd2fe2da32b2aa60aaea28a6cba82acc28ae4823aa89ba2290ace29bab3aca8ba2e36db08a63aab8eab8ab28ae862eb2ba4cf2aa2ea752ed9ef7adaa9a2ab6ba68bac3b9ba9b2882592ea63a2f220a697289aaa2eebeaaebafa3ff2dbbeb298ef87abeeb2e8edbaea78b0bb6d9a8a6cbaba64a29e6b72aaaaa2caafbf8baeb2abeeb67beae7bbace29a7bbafba9e29aacbaaaadabda7cfabbeae2cbfefbfbaabacb6fb6bbeeeefb6ea7e26faefffdbacbecaafaeb3bcbeab6ebffaaebf8babaebabfbecaecf3bebeb2faafb7dbefbe9beef6fbbfbefb2cbafbaaaafb3af6bbbef2bafab6feeefadfeeb6bbaeafdaefbefb7ebaebfbbe7baff6daafbfeb6fffffbdafebeafefbf9b2ebebbeffbdbedeebaefdfbf3fbebbefa6fb6fbebffefbffafbabfbffabffeaafbbeb6fbabebbbeffbbbaafebfefbeafffebfbfeb7ffeffafaeefffffebeffffb2ebeffefbafbffbefbeffbcfefffefaefebfaffaffbfbedbefbfefeffeef6ffeffefeeeffebefabfbfebefbeabeffffff9bfafeebafb6bbeeffefbffaffaffbffecfebbefbfdbfffafffffaffaffefaeffffbeffefa6eefebfffefbefbeffafbedbefaeaffefefeafffbbffffffefbfefffaeefeffafbfffeffaffefbfeaf9fbdfefffffefbeffefbfffebfeebbffeffeffefeefffffefaffbfefffaffbfabffffbbeefbfffffefbffffffeefefbeffbfbeeeeffefbbfffffffbfffefbeffefbefbffbffffebefbffbfafbffffbbfafbefffefeffffffbfbeffffffff6fbeffabfffbeffffbfefeffbffeffeffffbffbffaffbfefffbeffeffbfffffffbfffeffeffefbffbeffefbfffaebffbffbfffffbfffffbbfffffeffffbeffffbefaefbeffefbeffeffffbfbbefbaffffbeffefbfffeffffffffbffffbfefefefffffffbbfffffbfffffbffbffffffffffffffbefbeffffffffffbfffffbefffffefbfebefbeffffbffbfffbefffbffbfffffbefbffffffffffffffffffefbffffffffbffeffbffbeeffffeffeffffffefffbffbfffefbffbeffeffffbfbffffefffffffffffbffeffffffffffffffeffeffeffefbefbfffefbffbfffeffefffffffffffbffefffffffffffefffdfffffffeffefffffefbfefeffeefeffefffffffffffffbffffffffbfffffffffffffffefbffbfffffffffffbefbfffffffffeffffbffffffeffeffffbeffffffffffffffffbffffffffffffffbfffffbfffffbfffffbfffffffffeffbfbfffffffffefffffeffffffffefbfffffbffbfefefbfffffbfffffffffffbffbffbfffffffffffffffffffffefffffffbffbfffeffffbfffefffffffffffeffafbfffefffffffbffffffffffffffffffffffffefffffbfffefefffffefffffeffffbfffeffffffffffffffffffffffffffffbbfbffffffffffffefffffefbffffffefbfffefffffffffffffffffffffffffffffffbffffffefffffffffffffbbfffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffeffffbefbffffffffffffffffffefffffffbfffffffffefffffffffffefffffeffefffffffbefbfffffffffefffffffffffffffffffffffefffffffffffffbffffffffbfffefffffeffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffeffffffffffbfffffffffffffffefffffffbfffffffffffffffefffffffffffffffffffbffffffffffffffffffffffffffbffffffefffffffffffffbffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffbffffffffffffffbfffffbfffffffffeffefffffffffffffffffffbffffffffffffffffffffffffffffffffffffeffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffeffbfffffffffffffffffefffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffbffbfffffffffffffffffffffffffffffbffffffeffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffefffffffbfffefffffefffffffffffffffffffffffefffeffffeffffbfffffffffefffffffffffeffffffffffbffffffffffffffffffffffffefffffffffffffffffffffffeffefffffffffffffbffffffefffffffbffbefffffffffffffffffefbffffffeffffffffeffffffffefbefbfffefbffffffffffffffbffffffffffffffbffffdfffffffeffffffffffbfffffbffffffefbffbffffffefffffbffffbffffffffffdbfffffffffffffffffbffbeffffbfffefffffffffffefffffffffffffffeffffffffffefffffffffffefffffefffffbffefffffffffffefffffeffefffffffffffffffeffffedffefeffaffffbeffffbbdfeefffbffffffefffffeffefbffbffffcfffffffefffffeff6fbafffffffffebffbedffffedbedffff7efebf3fbffbefbedfeffffbffbfffefbffffffefbeffefbfdfffb6ffeffedbfff6efbffefbefb7ffbdfffbffbefffdfefb6bfeffffbbff7fbfdffcbbffefff7feff6ffbfbefbff9fffbdfafbf9feefadfaff63baffbfbefa7dbedfecafffefffdfeff6ff2eaefbdf9fdbedfedbfffefb3db6bb2ebebb7ebefa7dff9f2ebfdb6bf68d8fb7ab2eaad3ef96d3a9b68b7fb4ab80a6de30b29baf368d6cb69b3ba28a29bcdb6c021b28e2f369a42a29b0c3edb8c3e1c09a64b0f82583983d32d98cb68a2d901a02028 2232 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH69 : Grid := ⟨8, 1624, 0, (11, [0, 231, 693, 924]), [(5, (.both (.both (.dup 256 .one) (.add 384 .one)) (.add 1536 .one))), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (7, (.both (.dup 200 (.add 75 (.both (.both (.dup 50 .one) (.add 100 .one)) (.add 1100 .one)))) (.both (.dup 525 (.add 50 (.both (.dup 100 .one) (.add 450 .one)))) (.dup 25 .one)))), (4, (.both (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.both (.dup 28 .one) (.add 70 .one))))) (.add 28 (.dup 105 (.both (.dup 28 .one) (.add 70 .one))))) (.add 217 (.both (.dup 224 (.both (.dup 56 .one) (.add 112 (.dup 784 .one)))) (.add 28 (.both (.dup 588 (.both (.dup 168 .one) (.add 420 .one))) (.add 63 (.dup 315 .one)))))))), (1, (.both (.both (.dup 132 (.add 11 (.both (.dup 66 (.both (.dup 11 .one) (.add 44 (.dup 264 .one)))) (.add 22 (.both (.dup 264 (.dup 616 .one)) (.add 649 (.dup 407 .one))))))) (.both (.dup 275 (.add 66 (.both (.dup 33 .one) (.add 198 (.both (.dup 220 .one) (.add 605 .one)))))) (.both (.dup 44 .one) (.add 605 (.both (.dup 88 .one) (.add 374 .one)))))) (.add 1309 (.both (.dup 66 .one) (.add 220 .one))))), (8, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 (.both (.dup 29 .one) (.add 285 (.both (.dup 30 .one) (.add 80 (.both (.dup 48 .one) (.add 160 (.both (.dup 100 (.add 140 .one)) .one)))))))))))) (.add 1119 (.both (.dup 280 .one) (.add 480 .one)))))], addDigits 0x20040b140420010281081c5004214203034241240291041107000241241460053a00600103a4141443a309bc123d24108100490544844336565c88100c40923a08573914182127c51da5aa4110505db01744701655223954559e230cd55937f20d70c641443845c552ed8a05261fde6125f105a4fa8148544987d36fb41f5a45374567dd4b3adbdb0eeac5a7f11fae34ac15445deebf7e74d0fc5dedec4de76f1d99f6cc8cff75474fcdb9f335d7f1afdd5bbf3ff6add05db8d7fddfd9effeeef76dfbfb45bfec77e2fbdffffebc943fd5bdefd9fff395377baf77fdffbeadfb777d25ebd357fffe7c0ff424faa3bdf5b927f3273aeeffbdfbeefc971dd3bd07575f3a7e3f6b7f787ff9ffaf3ef1f3fef389bedfdc757f5a7fbe87e7dc7e7eeb6de6eb3f6fbbff7fffefbfffadb7dfeca77fb9fe7a7ffde7679cbdffff7fcd7fffdd7ff9267f75ffb9fb7ff7abdefdf3efdffeff5f8dedb7faf7daffe1eef7cfff779dfcffffbfdf7bfdfffbd5ffafbfe8e5fefbf5d8bda967bb7ffcedb7ceed43bfcfebf7cb5fb7778b17b2fbf2af2fdffefdef97ffdfbdef27ffdf3ffbf77efeefb7fffdbfefeedffb33ccfff67ee9fb77eaef6e9ff7f7afbedbd7f7b9ff65ffaff7773f76fff99df7fdbfeae4ff6a7f53f9e2ffae77e5ffef7ffdff667feff7fffecef6ffffa7ffebff7ff79dfedd77d5e9fbf9fffff3ff65f7d5fffbfbf0f5bffceee7ff7afdbad3feddf6feedfff7e7ff7dceff4ff5fefefcf273bbffdfdffffdeef66f3d7f9fbdffdfffe8fb6efffdfffffffefefff7fefffffeedcd5ffffffbfdeffeff7dfa5fbfff77f77b73ef9f8727f7e38fe5e7bfff77fff763ecf6d6fc3f3efffff7678febfff667fffff7fbf31bcefffff5f10fff5fbfedfddb4fffd776ef33bebefbefbb6ffffbfeee76fffdfbcc7ef6efbfff9efff67efde7dfd5df776fbffbdbf5dfdeeed9bfe1fff97bdffefe6f7dfdffa79b96bfccfbfedb6f7ffdb5fef5dcbdebfefdf7df2dfbb7fff6fbffcd7ffffffb5fd6cd976efedf73affff9cfffbeb7bfff7ffffdbbbedd557feeddb7f7dfff778efffffeddfa777f9bf23dfdbf5dfffd3ffa7ffbdaffbbf79eff6cf7bfff6ffbfb757efefffff6dfeff37fffff6eeffffff7f3ffeffcffffff7daffeff7ff6dff5dfeffcefdff9fd35beeedffdbffef6fdffffdaafef9ffffefbdffdffff3dffbcedefdfd77fefbffbffefb6ffff7d7ffbfff7dbdfedbeefefffffffffffbffff3dff5efe7bfffff7deffefbfe7fd6f7ffffefddfcb7ffffadfffffffdfffd7deffffffff7ffffffe7dddfefe7ffff7ffeffadfedfffefff7ffeffffffdffffffffffdfbfbf5ffffdfffbffdff6bff5ff7ffffffffffdffffffffffefffdffdeff7ff7fffffffffffdeffef7ffff7ffbffffffdfeefffdfffbbfffffffffeffffffffffffdffffffff3fff7fffffffffffeffbffe6fffffffffffdffffffffdfff7ffffffbdfffffbfff7f7ff4fdffffffbffffffffffbffffffffffffffffffffffffffffffffdfffff7ffefffffffffffffffb6ffff7ffffffffffffffff7fffffefdfdff76dffffffffffeffffffffffeffeffdffffedffffffffffffdfdffff7ffffffffffffffbffffffffffffeffffffef7ffffffff9fffdfff7effffffffffff7fffffffffff7ff77f7bffffffffffdb7effffffffffffffffdf9fffffe3fffdff7ffffdfffffffdfffffffedfffffe7fffffff3ffff7ffe5fb5ff3febfffcf7f7f6f7ebffefffffffffffdffffffffbddfefdffffffdbbfdffffffffffffffdff7fff7ffffffcfffffffffff7fdb7f7ffffbffff7ffbf7ffdfffb7ffbfffff3fffeffffdffe7ffffffffbffd7fff65e7df7fcf5fffefffffb7cffffd7ffeffff5fdbbefffcdfdf7f9df7ffff7f76fff5dd7efffbfffefb7fdbf9f7dffffffffdfff7ff7fffeffdffdff7fffffe6fbedfcfbb5fdff7fdfffecf7fffffff7fdebfffbbfb1fffaeeffffdff777f7b7fffdfdd76ffefb73fdd7bdffecb7fff7fbfffd7bfbfeffdbb7ffffbbfefebee7fdfbff7fbfffdeba7d79efdbeffedffffe55f857e3dffdda6eddfd2fdbd7dfef7ff3febf7e37bdefedff9a727bdcbb779fbdff6479b6bf7f8f7fdfefb1f27ed3efbd1f7f9fea7cdfddffd2ef8b5cbeaaf1f85dacd2ffad6ffffdf7f6e41bdef3f94eafb7b7a5f86e7096afaa39d9db3edda21a0d3e4bd760fff59d953772cedd2069fbdde43b6d13e887fb436a533eeeaef768125718ca463875b402db4bf327181d3a709a727b1414eb40e4d2037fd3f8207c2296de69a9c8e1a09c20522604348a0454632221506d328588916452320028231ac02017285f093600890720d8a1127819022681000644bb0000cb0004 992 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH74 : Grid := ⟨8, 1556, 2, (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), [(8, (.both (.dup 77 (.both (.both (.dup 154 .one) (.add 308 (.dup 231 .one))) (.add 1078 .one))) (.add 693 (.dup 616 (.dup 154 .one))))), (7, (.both (.both (.dup 132 (.both (.dup 99 .one) (.add 297 (.dup 198 .one)))) (.add 33 (.dup 165 .one))) (.add 792 (.both (.dup 231 (.dup 99 .one)) (.add 495 .one))))), (0, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 (.dup 80 .one))))) (.both (.dup 210 (.both (.dup 105 .one) (.add 525 .one))) (.add 375 (.both (.dup 160 (.add 80 (.dup 400 .one))) (.both (.dup 180 (.add 780 .one)) .one)))))))), (5, (.both (.dup 10 (.both (.dup 25 (.dup 5 .one)) (.add 55 (.dup 20 .one)))) (.add 100 (.both (.dup 40 (.add 15 (.both (.dup 20 .one) (.add 120 (.dup 80 .one))))) (.both (.dup 210 (.both (.dup 105 .one) (.add 525 .one))) (.add 375 (.both (.dup 160 (.add 80 (.dup 400 .one))) (.both (.dup 180 (.add 780 .one)) .one)))))))), (4, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 (.both (.dup 29 .one) (.add 285 (.both (.dup 30 .one) (.add 80 (.both (.dup 48 .one) (.add 160 (.both (.dup 100 (.add 140 .one)) .one)))))))))))) (.add 1119 (.dup 280 .one))))], addDigits 0x40008001005080802a408004244006832846118423280a11842100480221a01942900401482000d580a028484314e4a90b5210153d0b42c5901533465096e408075290c5298d4234dc210c4259c536241a84f36197cb0da424856152fa91b32b17d09c3d5e6ff8e27c9d6fa9f0bd8f7bfe2fed4b73f4f7fbeae3d8f53366faf7786f5ffdf7f9fb7ff6b46ded5f56dd6dfe3fdff7fbedd6ffedbfcdfdecffd7f3faff976ffdf69efffbcefc6fbffddfd37ffbbbf5fffcff9fdffdf67f7cfff6cff6f74df7fff775fff6fffefbfefe7ff6fbfff77ffd3fffdfb7fdf7deefffffff43f7deeb7bff7f7dfcfddff6fdde1f6fffffbf9ffffdfffffffffffffffbfb7fd3fdffff6d5fdffdbfff7ffcfffffffffffffffffffff7ffffdffdffffffffefffff7dfffffffffffffffdeffff7dffddfffffdfffffffdffffffffffffffff97fffdffffffffffff7ffffffffff77dffffffdffdfffefffdfffdfdfffdffff7ffffffffe7f7ffeff3fffff59ffff7fffffffffdbfffeff7ffbfbfdfffffffffedfff7fffffffffffffffffffffff7ffff7fbfffffffcffffffffdffffffbfffffffffffff7fffffffff7ff7fffffffdfffffffffffff7ff7fffffffffffffeffffdfefffffffffffffffffdff7fffffdffffffffffbfffffffdffffffffdfffffffdfffdfffffffffd7fbffffffffdffffff7fffffffffdfffffffffffff7ffdff7ff7fbfffffffdf7dbffffff7fffdffff7ffeffffff7fdfffffff7ffffffffffffffffdfffffff7fffdffffefffdfff7fdfffffffffffff7f7fdfffffffff7fdffffffffffffffffffffdffffdffffffdffff7ffff77ffeffffffffffffdfe7ffff7fbfffffffffddf7dfffffffffffffffffff7dffffbff7ffff7eff7fffffbfffdffff7dffff7fd7fffdfffdfffffffffedffff7ff7ffffdefffffffffffffdfffffff5f7ff5fffdf77ffffffdffdffffdffff7fffffffffdfdffffffffffff7ff7ffff7ff7dffdfffffffffffff7dffffffdffffffffffff7ffffffff7ffdfffffffffff65fefffffffffdffdf7dfefff77fffeff5ff7fbff77fbfdfffffff7ffffffffffffff7dffffffffffffff7fedffffffdfffffbfffffffff7fffffffb7dfefbfef77ffff7fffff7fffffffffdfffffffffbefefffeefdff7ffedffffeffffdfffffffdefff77fff7fffffdfff7f7fffffffdffffdfb7dffffffffff7ffefdffffdffdf7fefffffffffeffffbfff7d77dff7f7ff7fffdffffffffffeffffbfdffdf5ff77ffdb7ff7ffefffdbffbfdffdf7dffff7effffbdf7ffffdf7ffffffffff7dfeff3ddfffbfb7d5fff6ff6fbfffffffef7db7fb7ffb7def77fffff6ffdfdff97ffff7fff7fbeff7df7ffddbfffefffdf6d3dff6ffeff7def5ffff7f9eff7dfbfbffb7fdefdfffdff6df7ffff37df6ff4fffff6dbf5fdfffff6f7ffffde9ff7fff7ffdf7dffff6fbf7f7ef7fffdf7dbebffb7eff9ebffb7ffedf6ff6fbfebfb3fffefe7f7ffbfffeff79f6dbffbf6f6fffffe5ff5bcfded7ef6fdbffb7dbdff7df7fffcfffffffefabdf7ffdff7bfffffffffbfffbf7fdfddbefb6dfedffdfd9bfdb6bbedfbffdf7ffffe7fdfd7bdfffdfff7ff6ffb7dfefdafffdff9bffb7f3ffdfdbfcffdfeffcf7dfff9f3fb4dfbffff7fdfffbffb35fffff7ffefef7ed7ffbfffffbefffd8ed76ff6ff7ff7dbffbcfe7f97fd7dffbffffffb7fbbffffff9f7fbffffdffd775e7fbef7ffbfd7edefff6ff7f9eef7df7bf9fdfd3dd7fff6fb6637fbeddfdb7fbfffef9fe3fdb6fb7ffefb6d5bfffff4fba9f7f3efffb7dffffbdfbfe7ef7bffaf7e6ffdfffff5b7f7ff7fbf7f7dfd77bffef9fbff7fafbffdf69ee7fbfdeefff2fff7df7bfb5ff7ffff777bdf7f7efbbdf9f6fdfffffff5bee7bfdff4feef7fbefbf5ff7bcfffbf7f3fee7bdc7f7ff7eb5dfadc6f77db6f7a84f9ff7efd57e7dd3e3f6d79ff77bffbff77fefdefe74fcff9ed2b5f76b67b7f0eff75affb2edffefeeeefcf73f1ff3f7f6ae59dcfffdef2bf7a8fffffffeeffddeb5fefa3fd7a33bedeb8fab9fe9738f6fbdbaf5befe4df7ffcfdfffff3efe2bbed7b9bede6fe7ab76399bad7edec9dce3f4ac4b61a6f97e4edae5fc6e5facf4685efa77c6595ff69a65b86e6c97e20970c21db849acfacaecdb1ac5e7d63cbdd985229b2414c10c84a3c3d801492a4f9328c3506ed0a52c8a54d430a92640d1b2936298d30808a0ddd2246252180c653e632ecb506a454cb720253bd1090b084180c02cac4b5bcc392c44880e435cb40be66c245b1d9e430ea70105b38e60b8d9750360b8185399657858b29d20f2fb46230140342521807858e52145427ad623485340863420d2100e010660da4605c24050b421053494a609425693250882c414b9292841c0a0140282962c000b6080300047400825050a528021080b1084204832c20021000300822004100805040c0a100220880010812100420004210043008000080200002000000000300800080020000200802000020084010802084000002 892 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH68 : Grid := ⟨9, 1624, 0, (12, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(5, (.both (.both (.dup 256 .one) (.add 384 .one)) (.add 1536 .one))), (2, (.both (.dup 693 (.dup 231 .one)) (.add 1617 .one))), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (6, (.both (.dup 200 (.add 75 (.both (.both (.dup 50 .one) (.add 100 .one)) (.add 1100 .one)))) (.both (.dup 525 (.add 50 (.both (.dup 100 .one) (.add 450 .one)))) (.dup 25 .one)))), (9, (.both (.both (.dup 14 (.both (.dup 7 .one) (.add 35 (.both (.dup 28 .one) (.add 70 .one))))) (.add 28 (.dup 105 (.both (.dup 28 .one) (.add 70 .one))))) (.add 217 (.both (.dup 224 (.both (.dup 56 .one) (.add 112 (.dup 784 .one)))) (.add 28 (.both (.dup 588 (.both (.dup 168 .one) (.add 420 .one))) (.add 63 (.dup 315 .one)))))))), (8, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 (.both (.dup 29 .one) (.add 285 (.both (.dup 30 .one) (.add 80 (.both (.dup 48 .one) (.add 160 (.both (.dup 100 (.add 140 .one)) .one)))))))))))) (.add 1119 (.both (.dup 280 .one) (.add 480 .one)))))], addDigits 0x208900820a000a402e82102080a18082002800184880060c088900100901024008000000000000000000020120800804004a09000a008210000800004000a8848100800028f01048030820108800884208182120008000800800a00260a20308021800a8800c828808044b088002212234242000288201081100e0200968801a0610e0668180008000308680081a0808a00aa8300a2e004a2c00880d12082418024800b02b820880b49828a1682e9209291ac0088b89a98a9860524062a2091282e85c3a1a028a822800c82490ca288cf000206022808bb080a24c0eadbca60a20800020608a0e228a2aaac374ae00286293c9c28b4990ea28a06a09849a6a12c02a80ca28921968380820a0282f027a28a08b8886a98c0aa8b0b01b2282ca388afa4e8723283a89a4aa3a88a28e8ea48bc9b08a26aab878ba28608b486d8acb6aaa8b24668a80b28960828808aa88289ba8a8a24ae092888a82f86a93cb8c9a3c2eaa88cfae8b28988b28aa8a0886eae8e26aa0c28a2ca2982ce98aef3e19ade888499a8a28f2ea6bb2ba0caa98caaac8a836982eb09a2aa20baeb2a297aaf808ba8aa09aeceb9a8aacfb2faabbeba189daa6befba8fa8aeabadaaabe9a3cb4bb68acaf1faadafdb2e9612e0eecb0cafaba87a9d62a3eac6a2b2a8f281a0868aa6b6bba9e68aecaaab2ca6aab9baca2b7a88e8aaa93cb2aeacbfd7afbff82ebbea0eaaca2caafb68b2dbacbadfafaebbbeae6b2af2f8683e8aa99a9a2ab6faa8de9aea82aabcee7aaa92ea2daac9eeaabb9abacabaa2ae6eaedefe9a9a2cbabf6ba6ebfffe0bac869b7c8bb9eab6bbaebbfaacaefba7eefbaeb6ebabba5b68f6ea6afbcbebaeeafeaabba1bfbae8be09ebeedeadbaea28b3fbee22fbbfb2ffb6eedfbabbeeeab29a2eeec878a7bbafa3fbacafd3eaf7caedaeeeaaf6af2fba8a3cbafbabbe8babbe6ae9eeeee6fadaeababbe8beaa2eafeb2caafb6aeeeb2bbaeb6bbaebe3a7ff2ef6bdafa7ffafbefbe8b2f9affedf2cfa1aeaf6daabbf9becb2bbefffeaac8e8caea6aeebafca7fbefb2eaafbbcfaeb7fb3fbe8abcebdbeafeabefbeeff9fafb2ebfa9ffefebebeecfefaefaecbbfbeeae9faffec8afb2ea6fbefbeebbfb2faefbedeaca27babbfebefa2fbebbfffe2fefbfbbefbe7fede6bdabbfff7fa3ebffeaabbcbeeb6cabfbfefebb7ffafbbfbbcbffbbceefb6ffaebfbbfda6ffe7baeb7fbedaefb6fbeeebaba8ba8beabeae2fb7de2fababfffffa3ff2fbeffe6fef9eff79befaedf3fbeefaff6eafcf2fbebbaabafbfabfeffffedbedfa9bafb6fb3ebafbbbbeffbdeadbeebbfbeebc9be9febbaebffaefbe8feeb3dbedbfdbffcebfffeefff9b6ebefbffaeebffff9beaffefefbaaf3bfabbffbffb6fbfbfffbedffffffbfffbffedbfeb6cfeebefaeeffebedbebbffb2fbbeaaffafbedfefbffbef2effefaeabebffeaefbb8aeffbcb7ebefbfdf7fbbfbefbbbfefaefb2ffffbaefe8fefbeffffebffbebfff6fb6fbeeffebeffffbefbbffefffffffb7faedffbfeffeeb3bbefb7df6ffedfeebffffffefffbfeff6ffeffffffdfeefaffaebeffffe6ffebfeffefbeebfebebbbbbeff6efeeb7fb2ffefafff6fbffffcbbfbafeeebfffefbbfbeffefbeffffbefbffbffbbfeeffefbebfeafeabebfefbefffebffbfebfff6fbaebefbe9baefbfbefa7fbbfafefffffefeffeffefbbaffbbffbfffeefeea6fffefeffefbefbefb6ffefbfffefbedbefbffbefbeff6fbfffefbfffedbffbefffdbe3fffbffaefbbefedbf8bfdfefbafbbfbffbefafffeffffbbffbfbbffffb7fbeeffefefeefbeff2ffffbefefff7fbecb6fb7ffeffffbeff7dffefefbfcfffbedf7fbffbffb2deafb6fffdffbbafefdbeefeff6fbeebafbeebeebfe8fb9bfb7fb6feeffbffeffeebfdfefbebefffbffafefefadeafbeffadbefbffbe3badbeeeffbbdbefeffbfff2fbedfeebbfbace3fbfcafabfdfefbfef6ffefaaafbffefbbbbfdbafbbaeefeedffffbdbbfbfff3bb7fbeff6efecf2f3efff9bafb6fb3bfefbafbefbedbecbbfbefb6fb6eb7936bfeff6c8699efbfdb7ab2eb3faefb6ffecaec91faefb2fa3fbfee6cfedfecafe9b9f3dbbfb6fb3ffeeffcfeeffc9ebb3ebfa96fbbee6fbede7efbebeff3dbebb6dbfffefffcfffb7fb7ddfaef6f6ff6ba7ff7dffdfedbedbefffff4dbefbadfedbeeafdbbbbbdbfff2bbebbfc76efecbfebceb3efaebbeb2ba6cfaeaadb6d36cb6ab3bb3bbe7278beeaadb6cbecb79f2ff2beab765bedf3cb65be8b7c7673a8f65f6daaefafa6db5db7ca6efabb6fa4cfefbbca3d9beb28a7f36fae4f2ee27b6aafd9cfb28a3cf2faa5fe6b6da6c8f1b8b90ab27a2d264e3e3658e8ac5fdda4b925921a2c3eeb65aec9d122eb08b37348a28e6cb65ae488fd3ebbfb6386972aea5a6eee19cba3899ab64329f6fae4b0ceec9caf3ab45b2db6f70bff4b7daa9b4936af15a67127b7ef1534cbec929b6a925909a67a0c724248a69809a09900229220b6402020cae9b0ca08940100a21228800208908224a208051218012 2408 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL64 : Grid := ⟨7, 1368, 2, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343]), [(6, (.dup 550 (.dup 275 .one))), (7, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (3, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 53 (.both (.dup 10 .one) (.add 30 (.dup 36 .one))))))) (.add 4 (.both (.dup 16 (.add 11 (.both (.dup 24 .one) (.add 64 (.both (.dup 32 .one) (.add 64 .one)))))) (.both (.dup 36 (.add 22 (.both (.dup 18 .one) (.add 45 .one)))) (.both (.dup 30 (.dup 100 .one)) (.add 23 (.dup 112 .one))))))) (.add 161 (.both (.dup 216 (.both (.dup 108 (.both (.dup 54 .one) (.add 486 .one))) (.add 6 (.both (.dup 21 .one) (.add 120 (.dup 72 .one)))))) (.add 18 (.both (.dup 448 (.add 12 (.both (.dup 32 .one) (.add 128 (.both (.dup 48 (.add 192 .one)) (.dup 128 .one)))))) (.both (.dup 63 (.both (.dup 72 .one) (.add 387 .one))) (.add 30 (.both (.dup 30 (.dup 600 .one)) (.add 46 (.both (.dup 24 .one) (.add 80 (.both (.dup 60 (.add 84 .one)) (.both (.dup 79 (.add 609 .one)) (.dup 384 .one)))))))))))))) (.add 1119 (.both (.both (.dup 32 .one) (.add 95 .one)) (.add 140 (.both (.dup 16 (.add 20 .one)) .one)))))), (0, (.both (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 3 (.add 7 .one)) (.both (.dup 8 (.add 22 .one)) .one))))) (.add 8 (.both (.dup 3 (.add 12 (.dup 11 .one))) (.both (.dup 6 .one) (.add 27 (.both (.dup 9 .one) (.add 18 .one))))))) (.add 55 (.both (.dup 12 (.add 4 (.both (.dup 40 (.dup 68 .one)) (.add 3 (.both (.dup 21 .one) (.add 45 (.dup 42 .one))))))) (.both (.dup 25 (.both (.dup 24 .one) (.add 79 (.dup 40 .one)))) (.add 8 (.both (.dup 3 (.add 125 .one)) (.both (.dup 6 .one) (.add 26 (.both (.dup 18 (.add 36 .one)) .one))))))))) (.add 209 (.both (.both (.dup 180 (.add 15 (.both (.dup 12 (.add 15 .one)) (.both (.dup 24 (.add 75 .one)) (.both (.dup 45 .one) (.add 135 .one)))))) (.both (.dup 64 (.add 6 (.both (.dup 8 .one) (.add 40 (.both (.dup 48 (.add 80 .one)) .one))))) (.both (.dup 35 (.add 105 (.dup 210 .one))) (.both (.dup 168 .one) (.add 357 .one))))) (.add 366 (.both (.dup 480 (.add 24 (.both (.dup 32 (.add 40 .one)) (.both (.dup 64 (.add 200 .one)) (.dup 120 .one))))) (.both (.dup 54 (.both (.dup 180 .one) (.add 720 .one))) (.add 72 (.both (.dup 120 (.dup 192 .one)) (.add 27 (.both (.dup 4 (.add 221 .one)) (.both (.dup 25 .one) (.add 270 (.both (.dup 42 (.add 63 .one)) (.both (.dup 126 (.add 189 .one)) .one)))))))))))))))], 0x509000000240001000000010004000000800000040000010000040000000000002000000000000000000100000005000000000000040000020040000001000040100100000000000000000080000c40200402000240040000400000000000001001001000a002401407000804000010804c2060488002800048a000040000400000c00008000000000080000440c84020d000008004200a00800040008480000034bf5feefeff8cee6e7b8fef2ed12da390fbfffaff6fbfdbaff69e2d3edb7ffefbdf7ef9ff7abffdb7ef3df6fe7cebdfeff6fbfebebe3f9e86eff77fdddff5dfffffaefe7bffffef0004020400408450101010812000002800000408000010800422480880030000008400800404404000c02010800810c0009080a400c94000992080c024286908840b0102c0a020444020006490c02ca00808884009100028201014204140044c263048480c00200148081040145062a5009844000c0404020c0062002a5904044944308264184d0822420190e8001298ca24e24404c0144045eca0c8d023d87c2fc4001d0118a048480669e0080180a8caa490c68c81cc40494ca2d9c0ae00e808188428c119e870643ca8c002a84a08540fd827c42060d074bb7feafebfa8fe777b3feebff3efdf97ffeffefe6fb79fedf4b3edbedaffffff7f7ffdebfebc3cb7fe79fefaf8ffbdeff6ddfefeeebffed6efef7fdde3bfdfdbfdfefc9fffffffbfffffffffffdffffeffffff7efdbfebf8fffffbfffffffbbfff9fbf3fff7ffeb7dffffbffffbfffffafbff7fffffbffffffffffbfbebfdfbfffff7fffdff5ffffffbfff7bffffef484020080000431090043000900c834801040c044000508448014940e024080004800004008441020001c408050004201001048540c14068d000108000209a2800c040008000001461f3cdf98d967aa5e5e8667c5dffcf54cee5e852f6ecef6d19dce5f77df4eca7be68f947c883cc3cf73848e5587185384c464448b640b4721c0c62089887946152d4ecfd0849d2ab1e4edf026629724e96c3a18346a57a8338cbc3990b3ba4138184960432e81f7e8717e6ba6b2f1d48ee03fbb7e22e7a8da37a99fb91362b9b27bb877dabc20096592d2e611773ad6305400000000861809104481008880000400044000080403014099002c00c0010400040080014000200c0000801121000940108800004400100000010400420200000408000048004011a1011412001090804441100020014de08100688814c20d239241e0104c04020210224304003830001040025014a0331417204400100a10900130421700270220021402480040838810d21ab13882622031306c650248100122ba02664128321400a110641330610d8ac16532a1024160299261a41a05440a203501ea3170292830409880206052d0046129b1d1a3300160128005424b4091012202182413486207042520001200112a0852412c80120204101000102f0123000000011150200446000020080010000420890152400825020c82000822b160810827229211a0a03890302003083501b93a509130056e281520292881750419306383378738ba803170227066a07b3293b130977038862d31537435002962920020037560d102290a0000012900060b0021c104801008000200200840200120200214000408130000000000080015114004900d000000000000044004000000008000204200100009105000840040101001119008001001004200100140000000001b41000040048001001100001004009008000000000304000100185104084000000001000004040001000004000100000008000108a00a0000000120000804000c124924828040001001000000000018001200000040080020081000048008201008200200008040101008040201008000200000000001001000000008000001200040001000000000000000201200040000209000000000040000008010200010000201008040200008000000208000221000804201008220001908200a0100800020100814000990100420180006010100c00004100000000804820100804120120000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH76 : Grid := ⟨11, 1440, 0, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 125, 139, 143, 159, 167, 179, 191, 209, 223, 239, 251, 279, 287, 314, 319, 335, 359, 419, 447, 479, 503, 559, 575, 629, 671, 719, 839, 959, 1007, 1119, 1259, 1343]), [(0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (7, (.both (.dup 200 (.add 75 (.both (.both (.dup 50 .one) (.add 100 .one)) (.add 1100 .one)))) (.both (.dup 525 (.add 50 (.both (.dup 100 .one) (.add 450 .one)))) (.dup 25 .one)))), (11, (.both (.both (.dup 132 (.both (.dup 99 .one) (.add 297 (.dup 198 .one)))) (.add 33 (.dup 165 .one))) (.add 792 (.both (.dup 231 (.dup 99 .one)) (.add 495 .one))))), (1, (.both (.both (.dup 66 (.both (.dup 132 (.add 11 (.both (.dup 11 .one) (.add 44 (.dup 264 .one))))) (.both (.dup 33 .one) (.add 539 (.dup 154 .one))))) (.add 44 (.both (.dup 33 (.add 220 (.both (.dup 77 .one) (.add 385 (.dup 132 .one))))) (.both (.dup 55 (.add 385 .one)) (.dup 121 .one))))) (.add 913 (.both (.dup 176 (.dup 132 .one)) (.add 66 (.dup 330 .one)))))), (8, (.both (.both (.both (.dup 6 (.both (.dup 1 .one) (.add 3 (.both (.dup 10 .one) (.add 46 (.dup 14 .one)))))) (.add 4 (.both (.dup 20 (.both (.dup 60 (.add 75 .one)) .one)) (.add 11 (.both (.dup 24 (.dup 184 .one)) (.add 12 (.both (.dup 3 (.add 4 .one)) (.both (.dup 63 (.add 84 .one)) .one)))))))) (.add 279 (.both (.dup 30 (.add 40 .one)) (.both (.dup 48 (.add 120 .one)) .one)))) (.add 559 (.both (.dup 140 .one) (.add 240 .one)))))], subDigits 0x80070b29a0fe9c24cb289a6a9e281849e08aa6b286faa89baa3ac8ac12b22c26ea68538a2012e906862aaaea4aaab29be0a6bfa925a3a8a0a32acaa98a2a8b2fb2022eb70aaa88ab268aba22a0baaaa2aa7beceecfacaea0b088eb3249ebe6da6eb3ae28bb29fefafaa2aeecea84da3d2bfeaaae6b0f0acbae2eab62fad46fa2eb78a62bbefaeffefe0afbbaaae79ecabbebeeeefed4f93eafffbcdfa7bbfbfe8cd7ebf3f9dee7ab7bff8fedbebbfbb7be7fbbb6fce35bba6ff36dfe7e7bb7fffefef69fff0fffff7fffdffffbfe9bf767dbff77ff7bf6cfff9effebff1e7dfeffeefffffefffebf7edeeffdfffffa9cfbf7fbeefffffdffcbfeffbfffefddfffffd7dfbff7fffdffbbffffffffeffffff77f7fffffff6efff5aeffffffffffffffffeeffbfe7ff7effffffffff7fffdf7bfeeebbfdfffffffe7fffffffbfefbfbffefdffdffffbffbffffffffebffeffffffffffeffffb7ff7fbf7feffffefdfffffffbfefffffffeefdffffedfefffffffffffffffffffffff7fffff7fafbffbefbffbffffffffffefffdeffffcffbffbffffffffdfbffffffffffffffefffbfffb7fffeffffefeffeffffffffffffffffffffffbfffeffffffffefffffffffffffffffffffffffffffeffffbffffefeffffffffffffffffdfffffffffffffffffffffffffffefbf7ffffffbfffeffffffefffffffffffffeeffffffffffffffffffffffffeffdbfffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffbfffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9188 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000010000000000000000000000000000000000000000000000000000000000008000040000000000004000000000100000000000000000000000000404000000140040000000000000000000000044000200401080000000008000014020809010100010200100000000000040400100000100080000112000010e4050230015630c00015021801224404804501028400020058c0000100000004a0200000480588200506318cd40408002c2280e288046900834100004020004002243800208600080121008021a080424a0c04ac0b279500444a826af9aa7afb8eb6e4204812dfb7bb280b0e7fbcb3bdeed259492ebb5b745c9ca42f927fca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL65 : Grid := ⟨12, 1368, 0, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 447, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 671, 699, 719, 755, 767, 809, 839, 863, 899, 944, 1049, 1079, 1119, 1133, 1199]), [(12, (.both (.dup 275 .one) (.add 550 .one))), (0, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (4, (.both (.dup 12 (.add 1 (.both (.both (.dup 6 (.both (.dup 1 .one) (.add 4 .one))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 124 (.dup 52 .one))))) (.add 322 .one)))) (.both (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 38 (.dup 11 .one))))) (.both (.dup 62 (.both (.dup 63 .one) (.add 161 .one))) (.add 4 (.both (.dup 22 (.dup 85 .one)) (.add 31 (.both (.dup 29 (.add 124 .one)) (.dup 44 .one))))))) (.add 255 (.both (.dup 192 (.both (.dup 64 .one) (.add 224 (.dup 168 .one)))) (.add 24 (.both (.dup 128 (.add 360 (.dup 256 .one))) (.both (.dup 135 (.add 125 (.dup 405 .one))) (.both (.dup 70 (.add 280 .one)) (.both (.dup 98 .one) (.add 840 (.dup 160 .one)))))))))))), (9, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 53 .one)))) (.add 4 (.both (.dup 5 (.add 22 (.dup 8 .one))) (.both (.dup 11 (.dup 40 .one)) (.add 23 .one))))) (.add 62 (.both (.dup 9 (.both (.dup 15 (.add 18 .one)) (.both (.dup 45 (.add 72 .one)) (.dup 180 .one)))) (.add 1 (.both (.dup 40 (.add 16 (.both (.dup 48 .one) (.add 136 (.dup 64 .one))))) (.both (.dup 6 (.dup 416 .one)) (.add 20 (.both (.dup 45 (.add 186 (.dup 90 .one))) (.both (.dup 32 (.add 108 .one)) .one))))))))) (.add 566 (.both .one (.add 153 (.both (.dup 12 (.add 36 .one)) .one))))))], addDigits 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 11312 0x40000000000000000000001000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000400400000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000baebafbebfefb3ff3fbb3b6ffbabeebbebefefefffbeffafbffbffffdbffbffffefbffffbfcbeebffbfffefbffb7efefbaefafbbefbebaff2ebaab2e820f2e9a386ea7af2aaaef630000004000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000110000000000400000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000110000000000000000000000000000000000000010000000100100000000000400000000000000000000000000000004010000000000004000000000000000000000000400004004000000000000000000000000000000000000400400000000400100000000000400000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000010100000410100010010110400100000000000000000000000000000004000000000000400000000000010000100004000000000000000000000000000000004000000000000004000000000000000000000000400000004104000000000104100000100004000000004000404100410000010000100500004000004000000010000000010004004000000004000000000000000000000000000000010002001000000000000000000000000000000000000000000100000000000000000000000000020000000000000000024010000000004000000100400004000000400000004804000800000001010104000000000000000000000400400000000000010000000000000000000000000004000000000000020000000000100000000000000000000010400004040000000010000811000445000080400400000000000000480000000000400000000000000000000000000000000000000000010000000000000000800000000004410004000c041404020a08000028100008000001804000001001000008040009000000040041000000000000000000000240000000100000040001040000001040048101045005004100041009001045059c00144c11048400001108401101000401008000000400000500100000010000000000000000000000000000000000000000000000000000000000000000000004000000000008139700064c6000850c41110840014104040000800c040c090005000400410100000000000400000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH62 : Grid := ⟨9, 1457, 3, (0, [0, 11, 429, 693, 759, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), [(9, (.dup 715 (.both (.dup 286 (.dup 143 .one)) (.add 572 .one)))), (7, (.both (.dup 33 (.both (.dup 99 .one) (.add 198 .one))) (.add 297 (.both (.dup 198 (.dup 132 .one)) (.add 594 (.dup 231 .one)))))), (5, (.both (.dup 112 (.add 7 (.both (.both (.dup 42 .one) (.add 98 (.dup 224 .one))) (.add 882 .one)))) (.both (.both (.dup 21 (.both (.dup 14 .one) (.add 56 .one))) (.add 245 .one)) (.add 497 (.dup 168 .one))))), (8, (.both (.both (.dup 22 (.dup 44 (.both (.dup 11 .one) (.add 99 .one)))) (.add 88 (.both (.dup 33 (.add 66 .one)) (.dup 132 .one)))) (.add 297 (.dup 88 .one)))), (0, (.both (.dup 4 (.add 1 (.both (.both (.dup 2 (.dup 10 .one)) (.add 1 (.both (.dup 8 (.add 21 .one)) .one))) (.add 250 .one)))) (.both (.dup 48 (.add 47 (.both (.dup 16 .one) (.add 96 (.dup 144 .one))))) (.both (.dup 448 (.add 55 (.both (.dup 72 .one) (.add 168 (.dup 224 .one))))) (.both (.dup 42 (.add 20 (.both (.dup 21 .one) (.add 105 .one)))) (.both (.dup 8 .one) (.add 71 (.dup 312 .one)))))))), (1, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 16 (.add 38 (.both (.dup 24 .one) (.add 72 .one)))) (.both (.dup 5 .one) (.add 33 (.both (.dup 20 (.add 105 .one)) (.dup 35 .one))))))) (.add 223 (.both (.dup 24 (.add 32 .one)) (.dup 96 .one)))) (.add 447 (.dup 192 .one))))], subDigits 0x2daada82cc1c47f1651eb79267ff7bff7ffff97ffdfbfdf7d8 17012 0x240000000000000000000000000000000000000000040040000000000000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000000000008040000000000000000120000240040000300200021000000040430000422000400200820220001300101408308941184901a0982814440da04050505020480868f0a864a95a241a402b40006201223012000600a10005000520008140a40a000000a28029101000048000841214261400c7104804438820466140e0e02582520052c069c5a2765c3826292d830618d4b1c150f5dac4daed69a1ef86bc1bf041d5d050240ca1230a0a90a1b8d15102144014c116e941044a9d4080224480a8b4104104700826a9ae390f3042008930059b77b6d76173a3d75dbf38b9cb27be9fbdddfdde000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH63 : Grid := ⟨10, 1512, 0, (11, [0, 11, 22, 33, 44, 55, 66, 605, 693, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), [(0, (.both (.dup 99 (.both (.dup 297 .one) (.add 594 .one))) (.add 891 (.dup 396 .one)))), (3, (.both (.dup 54 (.dup 9 .one)) (.add 27 (.both (.dup 252 (.dup 216 .one)) (.add 90 (.both (.dup 18 .one) (.add 450 .one))))))), (1, (.both (.dup 22 (.both (.dup 44 (.both (.dup 11 .one) (.add 99 .one))) (.add 319 .one))) (.add 154 (.both (.both (.dup 66 .one) (.add 220 .one)) (.add 275 (.dup 88 (.dup 176 .one))))))), (10, (.both (.dup 44 (.both (.dup 22 (.both (.dup 11 .one) (.add 99 .one))) (.add 209 (.dup 88 .one)))) (.add 154 (.both (.dup 440 (.add 165 (.dup 110 .one))) (.both (.dup 66 .one) (.add 220 (.dup 143 .one))))))), (9, (.both (.dup 9 (.both (.dup 27 .one) (.add 54 .one))) (.add 81 (.both (.dup 36 (.both (.dup 54 .one) (.add 162 .one))) (.add 270 .one))))), (8, (.both (.both (.both (.dup 2 (.both (.dup 1 (.dup 5 .one)) (.add 11 (.both (.dup 4 .one) (.add 114 .one))))) (.add 20 (.both (.dup 8 (.add 3 (.both (.dup 4 .one) (.add 32 .one)))) (.both (.dup 21 (.dup 42 .one)) (.add 51 (.dup 24 (.dup 72 .one))))))) (.add 251 (.both (.dup 4 .one) (.add 36 (.dup 48 .one))))) (.add 503 (.both (.dup 72 .one) (.add 168 .one)))))], subDigits 0x106b14f1be339f7bce7fe53afb1deffeb6d7733f7fcffdff1fe7bfffdffbef7fff79bffdfffcf7ff7adffffffffff7ffff7ffefb7ffffffdffeffdfffffefffffffffdffffffffdf7fffdffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 15280 0x80100000000000000000000400000050020000042080110203404008010080100040080110220441002044089102210420ac1180300400c210410028041092102704e0bc1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH66 : Grid := ⟨10, 1397, 0, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221]), [(10, (.both (.dup 990 (.dup 165 .one)) (.add 495 .one))), (1, (.both (.dup 132 (.both (.both (.dup 99 .one) (.add 297 (.dup 198 .one))) (.add 891 .one))) (.add 33 (.dup 1089 (.dup 165 .one))))), (0, (.both (.dup 110 (.both (.dup 275 (.dup 55 .one)) (.add 605 (.dup 220 .one)))) (.add 1100 (.dup 165 .one)))), (6, (.both (.dup 21 (.both (.both (.dup 7 .one) (.add 14 .one)) (.add 77 .one))) (.add 49 (.both (.dup 280 (.add 84 (.both (.dup 28 .one) (.add 140 (.dup 560 .one))))) (.both (.dup 14 (.dup 154 .one)) (.add 56 .one)))))), (5, (.both (.both (.dup 10 (.both (.dup 5 .one) (.add 25 (.dup 30 .one)))) (.add 30 (.both (.dup 160 (.add 45 (.both (.dup 40 .one) (.add 80 .one)))) (.dup 70 (.dup 105 .one))))) (.add 415 (.both (.both (.dup 60 .one) (.add 140 .one)) (.add 540 .one))))), (7, (.both (.both (.both (.dup 4 (.both (.dup 3 .one) (.add 9 (.both (.dup 6 .one) (.add 18 .one))))) (.add 1 (.both (.dup 5 (.dup 33 .one)) (.add 54 (.both (.dup 6 (.add 8 .one)) (.dup 24 .one)))))) (.add 111 (.both (.dup 12 (.add 16 .one)) (.dup 48 .one)))) (.add 223 (.both (.both (.dup 32 .one) (.add 96 .one)) (.add 224 .one)))))], subDigits 0x841cc308c06015eacb84aa08420ca82c0da2140cb439af0ad22301eb8788661952b87dd1fd4f48c52f7ccb18dfa512efd6dfe7bd6a99c56babe2798f297fff7bd77faac67effafffee5ec737bfcf32aceb5d7f779ebfff5ea2fee7aeffdafc68fbfffa9db5d8defbbef5bdfaddbfefbff7ffed6bdfffd6afa30ef6ffdfe78dfe55efbfffffffffbddfffffffeb3873b7feffbeeffebf7fffffffdfff7edffffffbbeefbdffffaffffffd7fbfffffffffabf7ffffffff7fddefffffffffffefddffffffffffffb7ffffffefffff7fffeffffffffefffffffffffeb9fffffffffffdfbfffffffefffffe7fffffffffffdfffffffbfffbfdffffffff7ff7fbfffffffefffafffffffffffffffdfffffffffffffffffffff7fffffffffffffffeff7ffffffffffdfefffffffffffffffffffffffffffbffffffffffffffffffffffffffefffffffffdfffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffeffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffeffffffffffffffbffffff7fffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 9084 0x40000000000000000000000000000000000000000000000008000000800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000040000000000000000000010000000000000000001200000000000000000000000000010000000001000000000000000000000000000404000000000000148000000000100000000000000010000000000100000004000000004000000000010000000400000001000000000001000000040000000400000001001000000000010000100040004401500000010000000148010041000540000000000000010400000000140240000810000044000100010014080000000000a25200401040005020000000000080410000000005008000000000022124000000400506200010000008948010001000151800000000002911400080044145240004014c02a8dc210281100148ce0405a220daa52404000c1115e62080c088801acc7021804208793904202871aaae77124cb8e422d473800b261202af49010ad3840dd78800868d020af11400091850955b6808d69c626f9dc214387110f79ce044c8c694abd34846b4e3577cee36b1f3c8c7bdef02264e76a5dfe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL67 : Grid := ⟨4, 1300, 0, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 34, 39, 41, 44, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 111, 119, 134, 139, 143, 149, 159, 161, 174, 188, 191, 215, 223, 224, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 447, 449, 479, 485, 511, 524, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279]), [(0, (.both (.both (.dup 10 (.add 1 (.both (.dup 30 (.dup 38 .one)) (.add 2 (.both (.dup 50 (.dup 86 .one)) (.add 2 (.both (.dup 19 .one) (.add 264 (.dup 360 .one))))))))) (.both (.dup 400 (.add 4 (.both (.dup 43 .one) (.add 107 (.both (.dup 48 .one) (.add 208 (.dup 80 .one))))))) (.both (.dup 72 (.add 8 (.both (.dup 7 (.add 47 .one)) (.both (.dup 63 (.add 171 .one)) .one)))) (.both (.dup 25 (.add 19 (.both (.dup 155 .one) (.add 655 .one)))) (.both (.dup 7 (.dup 20 .one)) (.add 6 (.both (.dup 217 (.dup 343 .one)) (.add 182 (.both (.dup 32 (.add 67 .one)) (.both (.dup 135 .one) (.add 579 .one))))))))))) (.add 895 (.both (.both (.dup 4 .one) (.add 49 .one)) (.add 224 (.both (.dup 14 .one) (.add 80 (.both (.dup 16 (.add 80 .one)) (.dup 60 .one))))))))), (4, (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 36 .one))))) (.both (.dup 60 (.add 3 (.dup 80 .one))) (.both (.dup 42 (.add 119 .one)) (.dup 74 .one))))) (.add 4 (.both (.dup 5 (.add 20 (.both (.dup 2 .one) (.add 10 (.both (.dup 10 .one) (.add 65 .one)))))) (.both (.dup 12 (.add 11 (.dup 80 .one))) (.both (.dup 40 (.add 67 (.dup 63 .one))) (.both (.dup 32 (.add 123 .one)) (.dup 58 .one))))))) (.add 188 (.both (.both (.dup 180 (.add 36 (.both (.dup 12 (.add 15 .one)) (.both (.dup 24 (.add 75 .one)) (.both (.dup 45 .one) (.add 135 .one)))))) (.both (.dup 27 (.dup 99 .one)) (.add 21 (.both (.dup 14 .one) (.add 46 (.both (.dup 22 (.add 122 .one)) (.both (.dup 30 (.add 64 .one)) (.both (.dup 77 (.add 192 .one)) .one)))))))) (.add 378 (.both (.dup 360 (.add 33 (.both (.dup 48 .one) (.add 120 (.both (.dup 60 (.add 120 .one)) .one))))) (.both (.dup 189 (.both (.dup 108 .one) (.add 378 .one))) (.add 9 (.both (.dup 70 (.add 54 (.dup 420 .one))) (.both (.dup 128 (.add 64 (.dup 512 .one))) (.both (.dup 86 (.add 234 .one)) .one))))))))))), (1, (.both (.both (.both (.dup 1 (.both (.dup 6 (.both (.dup 2 .one) (.add 13 .one))) (.add 4 (.both (.dup 8 (.add 22 .one)) .one)))) (.add 11 (.both (.dup 2 (.add 4 (.both (.dup 10 (.add 14 .one)) .one))) (.dup 12 .one)))) (.add 44 (.both (.dup 36 (.both (.dup 18 (.add 9 (.dup 72 .one))) (.both (.dup 3 .one) (.add 15 .one)))) (.add 18 (.both (.dup 7 (.both (.dup 23 (.add 42 .one)) .one)) (.add 1 (.both (.dup 8 (.add 96 .one)) (.both (.dup 16 .one) (.add 56 (.dup 20 .one)))))))))) (.add 188 (.both (.both (.dup 64 (.add 3 (.both (.dup 8 (.add 24 .one)) (.both (.dup 128 .one) (.add 256 .one))))) (.both (.dup 126 (.both (.dup 18 (.add 171 .one)) (.dup 21 .one))) (.add 51 (.both (.dup 27 (.add 3 (.dup 162 .one))) (.both (.dup 60 (.add 180 .one)) (.dup 84 .one)))))) (.add 351 (.both (.dup 180 (.both (.dup 36 .one) (.add 90 (.both (.dup 108 (.add 342 .one)) .one)))) (.add 20 (.both (.dup 81 (.add 7 (.both (.dup 270 (.add 297 .one)) .one))) (.both (.dup 96 (.add 112 (.dup 352 .one))) (.both (.dup 48 (.add 400 .one)) (.both (.dup 56 (.add 280 .one)) (.dup 80 .one))))))))))))], subDigits 0x20000000000000000000a00020000800020000000808000040000000000000200000000000000000000200020000200040a08200020228200800200808268000a00000000008020000000820a20008000000000000004200200000808008200000000228200808000000200200000220000000008000000000000800020008000a080000082000002200202008008000002000000202202000000008002000000000000000282200000000002002200082002200000008000000000200008000000000088200202000000000002000000000bf5f7dfffdffd7dfffffdffff7d9ffff5fffffffffffdfffffffffdffdffffffffffdfffffdfbfffdffffffffffffffdfffdfddfdfff28000000000200008820000000000200200208000008020008800800000800028000820000000800200000200020000008000000200040a082000200202088082000080600008200000002082288000088200200000002008000002042002082082000200000080202200082975f7df7f9ffd75d77dfdffff7d97fff5ffffffffff7dfffff7fffdf5d7ffffff5ffdd7fffffb5ffdfffffdffff7fffdfffffddfddff0c82c924b2cb2c92430c964b2cb2c92cb24924b2c92492cb2d36db6d92536db6db6d249249249a49a6926924927927964926db6dffff68a08208260228a28828200808268208828008000800200800808a28028008000a00a28020204a00220200a008202202000202280288ff7f7ffffffdf7fffff7fdfff7df7fffdfffdfff77ffffffffffffff7dffbffdfffffffffffffdf7ddffdfdf7ff7dfffffdffff7fffff7ffffffffffffffffdffffffffffdffdffdf7fffffffffffffffffffffffffdffff5dffffffffffffffffdffffffffffffffffffffff7dfffffdfffffff7dffdfffffffffffffffdffffdf7dffffffffdf7fffff7dffffffdffdfdfffff7fffffdfffdffdffdffffffffff7bf5f7dffddfddfdff7ffdff7f7f9fff77f7ff7fffffffffffffffdd7fdfff7ffffffffffdfffbdffdfffff7ff7ffddfffffffdd7fff7f7fffffffffdffffffffffffffffffffdffffffff7fffdfff7fff7f7ffffbfffffffffffffdff7ffdfffffdffffffffff7ffffffffffbf5f7dfffdffd7dfffffdffff7d97fff7ffffffff7f7fffffffff7dffdffffffffffffffffffbffffffffffffffffffffffdfddfdfffffffffffffffffffffd7ffffffffffffffffffdffffffffff7ffffffffffffff7ffffffffffff8 1836 0x2000000080000000000000000000000000000000000000000000000000000009b5d34d34936f34d34d34934d349b4d3cfb4d34d3cd34dbcd249a6924d2492492692d96d96db2596dbe79edb6da65a22926b2492008a64224b2c96cb0cb2cb24b6cb24b6c924324b2492cb2cb24b2db6d965b0db6db6db6d84924924d869061a61a49279a5dd6d96db6dfffd2482c924b2cb2c92cb2c964b2cb2cb2cb24b2cb2c92c92cb2db6db6d925b6db6db6da49249249249a4926924925927964926db6e0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH64 : Grid := ⟨8, 1379, 2, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1089]), [(8, (.both (.dup 594 (.both (.dup 99 .one) (.add 297 .one))) (.add 396 .one))), (5, (.both (.dup 192 .one) (.add 288 .one))), (4, (.both (.both (.both (.dup 50 (.both (.dup 25 .one) (.add 150 (.dup 125 .one)))) (.add 125 .one)) (.add 425 (.dup 75 .one))) (.add 675 (.dup 350 .one)))), (2, (.both (.both (.dup 30 (.add 9 (.both (.dup 18 .one) (.add 63 (.both (.dup 45 .one) (.add 135 .one)))))) (.both (.dup 252 (.add 45 (.both (.dup 36 .one) (.add 120 .one)))) (.both (.dup 3 (.dup 18 .one)) (.add 12 (.both (.dup 75 (.add 510 .one)) .one))))) (.add 837 (.dup 210 .one)))), (7, (.both (.dup 210 (.add 35 (.both (.both (.dup 28 (.dup 98 .one)) (.add 63 (.dup 105 .one))) (.add 588 (.dup 420 .one))))) (.both (.both (.dup 49 (.both (.dup 7 .one) (.add 28 (.dup 91 .one)))) (.add 14 (.both (.dup 7 .one) (.add 168 .one)))) (.add 497 (.both (.dup 21 .one) (.add 196 (.dup 245 .one))))))), (0, (.both (.both (.both (.dup 21 (.both (.dup 7 .one) (.add 14 (.both (.dup 42 .one) (.add 84 .one))))) (.add 49 (.dup 14 .one))) (.add 133 (.both (.dup 210 (.both (.dup 28 .one) (.add 70 (.dup 105 .one)))) (.add 35 (.both (.dup 14 .one) (.add 77 (.both (.dup 28 .one) (.add 252 .one)))))))) (.add 693 (.both (.both (.dup 56 .one) (.add 140 .one)) (.add 245 (.dup 105 .one))))))], subDigits 0x2a20c268a238a878986c585ac9aac93faa349b3e0e382e3f08269b0ecebbcfce4fd7ef59efbfd7e2ebefedffedbbfea3bafffef9ef7bfcfdfafeeaffffffabfebeffbfffffff9f7fffefffafefebfffeffffefefffffefffefeffbfbffffffffffffffbefafffbfffbfffffefffffffffffffffbfffffffffeffffffffffffffffffffffffbfefffffffefffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8808 0x10000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000400000010000000000000000400000000000000000000000004000000000000000000000010000000000000000400000000000000000000000000000000000000000000000000010000010000010400000000000410000000000000000000010010000000090000400010000000000000000000000000000000000000000000004000480000010000000000000000000000000000000010000000000000000000010000000000000000000000000000000000000000000000000000000080000020400402002000010000000000000000000000000004000000500000000010800000010000000000010000080100000400030404000104510010210022000000020000000580180080010000184000012100400524040000000c00104000824402032000120084410110102412100082180080410c02982900404030490192c30184418902002030500402994000002020482034104004034412d36594130422010c120165201044809244934a01001148d4110422406500d961b4424dd7532d841065b4992d911b75151b1da003043059053a516d93c32db6012d56c80c7e1890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL68 : Grid := ⟨6, 1222, 0, (9, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 14, 17, 29, 35, 39, 74, 143, 242, 255, 335, 359, 383, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 566, 575, 629, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), [(0, (.dup 550 (.dup 275 .one))), (2, (.both (.dup 5 (.both (.dup 30 (.add 4 (.both (.dup 10 .one) (.add 65 .one)))) (.both (.dup 2 (.both (.dup 1 .one) (.add 24 .one))) (.add 15 (.dup 119 .one))))) (.add 11 (.both (.dup 64 (.add 52 (.both (.dup 32 (.dup 160 .one)) (.add 16 (.dup 368 .one))))) (.both (.dup 4 (.add 2 (.both (.dup 10 .one) (.add 42 .one)))) (.both (.dup 100 (.both (.dup 188 .one) (.add 688 .one))) (.add 30 (.both (.dup 18 (.add 21 (.dup 162 .one))) (.both (.dup 35 (.add 133 (.dup 350 .one))) (.both (.dup 30 .one) (.add 238 (.both (.dup 70 .one) (.add 360 (.dup 256 .one)))))))))))))), (3, (.both (.dup 27 (.both (.both (.dup 54 (.add 8 (.both (.dup 18 .one) (.add 126 .one)))) (.both (.dup 3 (.add 4 (.dup 10 .one))) (.both (.dup 2 .one) (.add 242 (.both (.dup 45 .one) (.add 135 .one)))))) (.add 539 .one))) (.add 1 (.both (.dup 40 (.add 18 (.both (.dup 20 (.dup 100 .one)) (.add 4 (.both (.dup 48 .one) (.add 104 (.dup 192 .one))))))) (.both (.dup 416 (.add 2 (.both (.dup 12 .one) (.add 66 (.both (.dup 186 .one) (.add 378 .one)))))) (.both (.dup 84 (.add 10 (.both (.dup 9 .one) (.add 114 (.dup 114 .one))))) (.both (.dup 4 (.dup 8 .one)) (.add 5 (.both (.dup 72 (.add 569 (.dup 432 .one))) (.both (.dup 32 (.add 185 .one)) (.both (.dup 77 .one) (.add 713 (.dup 225 .one))))))))))))), (6, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.both (.dup 8 .one) (.add 36 .one))))))) (.add 15 (.both (.dup 2 (.both (.dup 14 (.dup 24 .one)) (.add 32 .one))) (.add 29 (.dup 15 .one))))) (.add 69 (.both (.dup 3 (.add 2 (.both (.dup 9 .one) (.add 33 .one)))) (.both (.dup 10 (.dup 20 .one)) (.add 26 .one))))) (.add 119 (.both (.both (.dup 32 (.add 8 (.both (.dup 24 (.add 40 .one)) (.dup 128 .one)))) (.both (.dup 5 (.add 15 (.both (.dup 40 .one) (.add 180 .one)))) (.both (.dup 6 (.add 24 .one)) (.both (.dup 12 (.add 204 .one)) (.both (.dup 15 (.add 90 .one)) (.both (.dup 63 (.add 69 .one)) .one)))))) (.add 230 (.both (.dup 32 (.add 50 (.both (.dup 48 .one) (.add 240 (.both (.dup 96 (.add 128 .one)) .one))))) (.both (.dup 21 (.add 34 (.dup 120 .one))) (.both (.dup 7 (.add 210 .one)) (.both (.dup 10 .one) (.add 28 (.both (.dup 25 (.add 297 .one)) (.both (.dup 36 (.add 162 .one)) .one))))))))))))], subDigits 0x200000000023ffffff7b200000000000020e0003ff77f5df5d77f7f77f77ff77d75ffff77fffffffffffdffffffffffdf7ffffff75ffddffffffffd7fffdff7f7fffffffffdfffffdffdff7ffddf7dfff7d77ff7df77d7dfffff7fffffffffff5fffffdf7df5f7ffffff7dfffdffffff7ff4200a00200000000000200208200208008020000000200000000000020020000000000800000000208200000000000000000000008003dff5ffdf7fffffffffdffdf7dffdf7ff7fdfffffffdfffffdffffffdffdffffffffff7ff7fffffdf7df7ffffffffffffffffffff7ffc200800200000000000000208000008000000000000000000000000020020000000000800000000008000000000000000000000000003dff7ffdf7ffffffffffffdf7fffff7ff7ffffffffffffffffffffffdffdffffffffff7ffffffffdf7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00020084dffffffffffffdf1fffe00880a20a28808288088208828a00008800000000000a0000020820a080000008a0002000000800c 7416 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL72 : Grid := ⟨8, 1060, 1, (0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 34, 39, 41, 44, 47, 49, 62, 63, 69, 74, 80, 83, 89, 95, 104, 111, 125, 134, 174, 188, 199, 215, 224, 242, 314, 377, 404, 447, 485, 524, 539, 566, 629, 674, 699, 809, 863, 899, 944, 971]), [(8, (.dup 550 (.dup 275 .one))), (6, (.both (.dup 3 (.both (.dup 6 (.both (.dup 2 .one) (.add 14 .one))) (.add 1 (.both (.dup 30 (.dup 40 .one)) (.add 25 (.both (.dup 21 (.add 33 .one)) .one)))))) (.add 7 (.both (.dup 32 (.both (.dup 48 (.add 8 (.dup 64 .one))) (.both (.dup 216 .one) (.add 632 .one)))) (.add 6 (.both (.dup 80 (.add 6 (.both (.dup 8 .one) (.add 50 (.dup 130 .one))))) (.both (.dup 14 (.add 22 (.dup 139 .one))) (.both (.dup 5 (.add 301 .one)) (.both (.dup 33 (.add 196 .one)) (.both (.dup 36 (.add 40 .one)) .one)))))))))), (0, (.both (.dup 6 (.both (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 30 .one))))) (.both (.dup 3 .one) (.add 63 (.both (.dup 20 .one) (.add 146 .one))))) (.add 377 (.dup 102 .one)))) (.add 4 (.both (.both (.dup 100 (.both (.dup 5 (.add 30 .one)) (.both (.dup 20 (.add 55 .one)) (.dup 23 .one)))) (.add 11 (.both (.dup 18 (.add 11 (.both (.dup 36 .one) (.add 117 .one)))) (.both (.dup 3 (.add 173 (.dup 51 .one))) (.both (.dup 4 (.add 236 .one)) (.both (.dup 16 .one) (.add 56 (.both (.dup 40 .one) (.add 152 .one))))))))) (.add 265 (.both (.dup 360 (.both (.dup 8 (.add 10 .one)) (.both (.dup 90 .one) (.add 234 .one)))) (.add 45 (.both (.dup 448 (.add 5 (.both (.dup 64 (.add 128 .one)) (.dup 256 .one)))) (.both (.dup 12 (.add 9 (.dup 96 .one))) (.both (.dup 135 (.add 90 (.dup 405 .one))) (.both (.dup 84 (.add 441 .one)) (.dup 245 .one)))))))))))), (2, (.both (.both (.both (.dup 13 (.both (.dup 4 (.both (.dup 2 .one) (.add 7 .one))) (.add 1 (.both (.dup 3 (.add 30 .one)) (.both (.dup 23 (.add 25 .one)) .one))))) (.add 3 (.both (.dup 6 (.both (.dup 18 (.add 32 .one)) .one)) (.add 5 (.both (.dup 8 (.add 47 .one)) (.dup 19 .one)))))) (.add 69 (.both (.dup 224 (.add 26 (.both (.dup 4 .one) (.add 16 (.both (.dup 14 .one) (.add 112 (.dup 32 .one))))))) (.both (.dup 9 (.add 2 (.both (.dup 3 .one) (.add 144 .one)))) (.both (.dup 48 (.add 10 (.both (.dup 18 (.add 64 .one)) .one))) (.both (.dup 35 (.dup 70 .one)) (.add 90 (.both (.dup 5 (.add 240 .one)) (.both (.dup 60 (.add 140 .one)) .one))))))))) (.add 559 (.both (.both (.dup 7 .one) (.add 70 (.both (.dup 8 (.add 10 .one)) .one))) (.add 112 (.both (.dup 3 .one) (.add 28 (.both (.dup 10 (.add 100 .one)) (.dup 68 .one)))))))))], subDigits 0x1 8916 0xfffefffffbffefffffffffeffffffffffffffffffffffffffffffffffffbeffbfffffffbffffffffffffffffffffffffeffefffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffefffffffaffbfbfffffbffbefffffffffffbfffffffffffbffffffffefffffbffefffffffffeffffffffffffffffffffffffffffffffffffbeffbfffffffbffffffffffffffffffffffffeffeffffffff000000000000000000000000000000000000000000000004000000010000000500404000004004100000000000400000000000400000000100000400100000000010000000000000000000000000000000000004100400000004000000000000000000000000100100000001000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH72 : Grid := ⟨8, 1513, 4, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 253, 264, 319, 385, 429, 451, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(8, (.both (.dup 715 (.add 143 (.dup 286 (.dup 143 .one)))) .one)), (3, (.both (.dup 256 .one) (.add 384 .one))), (6, (.both (.dup 66 (.add 33 (.both (.dup 99 .one) (.add 198 (.dup 198 .one))))) .one)), (2, (.both (.dup 100 (.add 25 (.both (.both (.dup 25 .one) (.add 50 (.dup 200 .one))) (.add 550 .one)))) (.both (.dup 325 .one) (.add 500 .one)))), (0, (.both (.both (.dup 20 (.add 4 (.both (.dup 3 .one) (.add 15 (.both (.dup 30 .one) (.add 60 (.dup 60 .one))))))) (.both (.dup 168 (.add 6 (.both (.dup 24 (.add 25 .one)) (.dup 105 .one)))) (.both (.dup 2 (.add 1 (.dup 12 .one))) (.both (.dup 9 .one) (.add 34 (.both (.dup 29 .one) (.add 285 (.both (.dup 30 .one) (.add 80 (.both (.dup 48 .one) (.add 160 .one))))))))))) (.add 699 (.both (.dup 100 .one) (.add 420 .one))))), (4, (.both (.both (.dup 7 (.both (.dup 14 .one) (.add 28 .one))) (.add 49 (.both (.dup 7 (.dup 49 .one)) (.add 14 (.dup 14 .one))))) (.add 119 (.both (.both (.dup 84 (.both (.dup 14 .one) (.add 42 .one))) (.add 154 (.both (.dup 21 (.add 35 .one)) .one))) (.add 294 (.both (.dup 28 .one) (.add 84 .one)))))))], addDigits 0x1515040501104010550451104150114515055455045114504411001455505401545154010455444105151401054551504505155541154154154555455551454515555555455545144545155441455455544545555451155554114555555555455555515051555545544555555555555555515155451555555555555555555555555555555555515555555555555555555555555555155155555155555555551555555555555555155555555545551555555555555555555555555545555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555455555555555555555555555555555555555555555545555455555555555551555555155555455555555545555555555555555555555555155551555551555555555555515555555455555555555555555554555555555555545555555555555555555515555145545555554555555551555555155555551555555554555555555555515555155155555555555555141555545544555555441555555155145555554115555555155455515545555555545551555115545515544555544055555555541555555555545441441541554541455455551154545554155551545505155551555545555455544441555045501115450041545555111145414115551515551541054514545151541501555140015544545145455110055510401415051450141155140415515151411104555555054104101555445045115555410515105501455145500445544501141405105541510504501041145115150145510505141100104141054104001010541500005415444000415401511404014454141440400150104111441551401545044000154150001014401040040010004001401000000000000000000000000000000000000000000000000000000000000000000000000040041101054004000101000514110004000100005104011 2000 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL74 : Grid := ⟨7, 1150, 0, (10, [0, 10, 23, 764, 956, 1004, 1076]), [(0, (.dup 286 (.both (.dup 143 .one) (.add 715 .one)))), (1, (.both (.dup 44 (.both (.dup 22 (.both (.dup 11 .one) (.add 99 .one))) (.add 220 .one))) (.add 88 (.both (.dup 99 (.dup 66 .one)) (.add 198 (.dup 88 .one)))))), (6, (.both (.dup 2 (.both (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.dup 30 .one))) (.add 447 .one))) (.add 8 (.both (.dup 6 (.both (.dup 66 (.dup 135 .one)) (.add 153 .one))) (.add 12 (.both (.dup 4 (.both (.dup 11 .one) (.add 35 (.dup 52 .one)))) (.add 14 (.both (.dup 175 (.add 70 (.both (.dup 35 .one) (.add 70 .one)))) (.both (.dup 1 (.add 189 .one)) (.both (.dup 5 .one) (.add 93 (.both (.dup 7 .one) (.add 160 .one))))))))))))), (7, (.both (.both (.dup 10 (.both (.dup 36 (.add 2 (.dup 50 .one))) (.both (.dup 3 .one) (.add 6 (.both (.dup 24 .one) (.add 192 .one)))))) (.add 1 (.both (.dup 132 (.both (.dup 8 (.add 25 .one)) (.both (.dup 36 (.add 45 .one)) .one))) (.add 4 (.both (.dup 168 (.both (.dup 14 .one) (.add 49 .one))) (.add 9 (.both (.dup 16 (.add 224 .one)) (.both (.dup 19 .one) (.add 146 (.dup 30 .one)))))))))) (.add 502 (.both (.both (.dup 36 .one) (.add 72 (.both (.dup 42 (.add 54 .one)) .one))) (.add 252 (.both (.dup 240 (.add 12 (.both (.dup 30 (.add 42 .one)) .one))) (.both (.dup 64 (.add 44 (.dup 96 .one))) (.both (.dup 45 (.add 144 .one)) .one)))))))), (3, (.both (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 80 (.both (.dup 24 .one) (.add 96 .one))) (.add 56 (.both (.dup 3 .one) (.add 68 (.dup 112 .one))))))))) (.both (.dup 25 (.add 6 (.both (.dup 3 .one) (.add 18 (.both (.dup 11 (.add 20 .one)) (.both (.dup 40 (.add 110 .one)) (.dup 55 .one))))))) (.both (.dup 63 (.both (.dup 26 .one) (.add 125 (.dup 36 .one)))) (.add 4 (.both (.dup 6 (.add 205 .one)) (.both (.dup 49 .one) (.add 139 (.dup 80 .one)))))))) (.add 287 (.both (.dup 27 (.dup 90 .one)) (.add 32 (.both (.dup 30 (.dup 130 .one)) (.add 4 (.both (.dup 48 (.add 60 .one)) (.dup 180 .one)))))))) (.add 559 (.both (.dup 16 .one) (.add 70 (.both (.dup 3 (.add 42 .one)) (.dup 10 .one)))))))], subDigits 0x8 11192 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL63 : Grid := ⟨6, 1074, 0, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 39, 41, 44, 47, 49, 53, 59, 62, 63, 69, 71, 74, 79, 89, 95, 99, 104, 111, 134, 139, 143, 149, 159, 167, 174, 188, 191, 199, 224, 251, 255, 287, 314, 319, 349, 377, 383, 399, 419, 431, 447, 449, 479, 503, 511, 524, 539, 559, 575, 599, 629, 639, 671, 674, 699, 719, 755, 767, 799, 895, 944]), [(0, (.dup 1001 .one)), (6, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 13 (.both (.dup 8 (.add 13 .one)) (.dup 66 .one))))) (.add 8 (.both (.dup 23 (.both (.dup 31 .one) (.add 96 .one))) (.add 7 (.both (.dup 2 (.dup 38 .one)) (.add 29 (.both (.dup 30 (.dup 275 .one)) (.add 95 (.both (.dup 32 (.add 28 (.dup 56 .one))) (.dup 184 .one)))))))))) (.add 447 (.both (.dup 35 (.add 77 (.dup 115 .one))) (.both (.dup 9 (.add 119 .one)) .one)))) (.add 799 (.both (.both (.dup 24 (.add 40 .one)) .one) (.add 145 (.dup 63 .one)))))), (5, (.both (.both (.dup 3 (.both (.dup 23 (.both (.dup 1 .one) (.add 8 .one))) (.add 2 (.both (.dup 12 (.add 57 .one)) (.both (.dup 15 .one) (.add 39 .one)))))) (.add 6 (.both (.dup 6 (.add 1 (.both (.dup 16 (.add 40 .one)) (.dup 76 .one)))) (.both (.dup 9 .one) (.add 29 (.dup 20 .one)))))) (.add 99 (.both (.both (.dup 28 (.both (.dup 124 .one) (.add 250 (.dup 162 .one)))) (.add 8 (.both (.dup 45 (.add 36 (.both (.dup 126 .one) (.add 336 (.dup 150 .one))))) (.both (.dup 56 (.add 4 (.dup 88 .one))) (.both (.dup 112 (.add 212 (.dup 240 .one))) (.both (.dup 18 .one) (.add 67 .one))))))) (.add 656 (.both (.dup 64 (.add 44 (.dup 96 .one))) (.both (.dup 45 (.add 144 .one)) (.dup 268 .one)))))))), (3, (.both (.both (.both (.dup 5 (.add 1 (.both (.dup 30 (.add 3 (.both (.dup 10 .one) (.add 65 .one)))) (.both (.dup 2 .one) (.add 25 .one))))) (.both (.dup 9 (.add 2 (.both (.dup 18 (.add 51 .one)) (.dup 132 .one)))) (.both (.dup 4 (.add 13 (.dup 7 .one))) (.both (.dup 16 (.add 95 .one)) (.both (.dup 35 .one) (.add 127 .one)))))) (.add 159 (.both (.dup 126 (.add 2 (.both (.dup 14 (.add 48 .one)) (.both (.dup 27 .one) (.add 90 (.both (.dup 36 (.add 72 .one)) .one)))))) (.both (.dup 120 (.both (.dup 21 (.add 224 .one)) (.dup 40 .one))) (.add 15 (.both (.dup 48 (.add 257 (.dup 80 .one))) (.both (.dup 9 (.add 41 .one)) (.both (.dup 13 (.add 68 .one)) (.both (.dup 17 .one) (.add 95 (.both (.dup 30 .one) (.add 297 .one)))))))))))) (.add 639 (.both (.both (.dup 3 (.add 32 .one)) (.both (.dup 30 (.add 170 .one)) (.dup 60 .one))) (.add 256 (.both (.dup 4 .one) (.add 49 (.both (.dup 12 (.add 15 .one)) (.both (.dup 42 (.add 63 .one)) .one)))))))))], addDigits 0x8000000200000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000000000000000000000000000000000000000000000200000008000000000000000800000000000000000000000000000000000200000000000000008200008000000200020a22000ff7c1c0000000000000001fffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffff7ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000008000000200000000000008000000000000000000000200000008000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fffff7dfffffffffffffffffffffffffffffffffffdfffffff7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000008000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000008000000000008000000000000000000000000000fffdfffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffff7dfffffffffffdf7fdf5d5fff0003e3fffffffffffffffe 3272 0x200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL76 : Grid := ⟨3, 1300, 0, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 80, 83, 95, 99, 111, 134, 143, 159, 161, 167, 174, 188, 199, 209, 223, 224, 242, 255, 269, 279, 287, 314, 319, 335, 349, 377, 399, 404, 431, 447, 449, 479, 485, 503, 511, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214, 1259, 1279, 1295]), [(0, (.both (.both (.dup 2 (.both (.dup 4 (.both (.dup 1 .one) (.add 9 .one))) (.add 17 (.both (.dup 3 (.add 7 .one)) (.dup 22 .one))))) (.add 8 (.both (.dup 9 (.add 6 (.dup 21 (.dup 39 .one)))) (.both (.dup 11 (.add 61 .one)) (.both (.dup 12 .one) (.add 26 .one)))))) (.add 89 (.both (.both (.dup 45 (.both (.dup 15 .one) (.add 135 (.both (.dup 180 .one) (.add 405 .one))))) (.add 50 (.both (.dup 243 (.add 103 (.both (.dup 42 (.add 282 .one)) .one))) (.both (.dup 35 (.dup 175 .one)) (.add 49 (.both (.dup 63 .one) (.add 189 (.both (.dup 128 (.add 134 .one)) .one)))))))) (.add 855 (.both (.dup 15 (.add 255 .one)) (.both (.dup 16 (.add 335 .one)) (.both (.dup 32 (.add 175 .one)) (.both (.dup 105 .one) (.add 315 .one)))))))))), (1, (.both (.both (.dup 4 (.both (.dup 2 (.both (.dup 1 .one) (.add 9 .one))) (.add 19 (.both (.dup 28 (.add 8 (.dup 52 .one))) (.both (.dup 16 .one) (.add 120 .one)))))) (.add 8 (.both (.dup 6 (.both (.dup 12 .one) (.add 33 (.both (.dup 22 .one) (.add 78 (.dup 42 .one)))))) (.add 21 (.both (.dup 9 (.add 15 (.both (.dup 18 .one) (.add 51 .one)))) (.both (.dup 5 .one) (.add 51 (.both (.dup 7 (.add 47 .one)) (.dup 79 .one))))))))) (.add 179 (.both (.both (.dup 60 (.both (.dup 12 .one) (.add 30 (.both (.dup 114 .one) (.add 270 .one))))) (.add 9 (.both (.dup 64 (.add 27 (.both (.dup 8 .one) (.add 40 (.dup 192 .one))))) (.both (.dup 21 (.add 126 .one)) (.both (.dup 45 (.add 171 .one)) (.both (.dup 54 .one) (.add 315 .one))))))) (.add 380 (.both (.dup 180 (.add 16 (.both (.dup 54 .one) (.add 396 (.dup 108 .one))))) (.both (.dup 81 (.add 7 (.both (.dup 270 (.add 297 .one)) .one))) (.both (.dup 48 (.add 112 (.dup 288 .one))) (.both (.dup 128 (.add 80 (.dup 256 .one))) (.both (.dup 280 .one) (.add 560 .one))))))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 (.dup 8 .one)))))) (.add 11 (.both (.dup 2 (.add 4 (.both (.dup 10 (.add 14 .one)) .one))) .one))) (.add 44 (.both (.dup 30 (.both (.dup 9 (.dup 51 .one)) (.add 5 (.both (.dup 10 .one) (.add 20 (.dup 50 .one)))))) (.add 3 (.both (.dup 16 (.both (.dup 8 .one) (.add 64 (.dup 32 .one)))) (.add 15 (.both (.dup 18 .one) (.add 45 (.dup 32 .one))))))))) (.add 161 (.both (.both (.dup 30 (.both (.dup 18 .one) (.add 78 (.both (.dup 80 .one) (.add 210 .one))))) (.add 6 (.both (.dup 32 (.both (.dup 56 .one) (.add 232 .one))) (.add 7 (.both (.dup 36 (.add 14 (.dup 99 .one))) (.both (.dup 15 (.add 350 .one)) (.both (.dup 21 (.add 209 .one)) (.both (.dup 56 (.add 105 .one)) (.dup 273 .one))))))))) (.add 398 (.both (.dup 192 (.add 16 (.both (.dup 24 (.add 72 .one)) (.both (.dup 48 (.add 384 .one)) .one)))) (.both (.dup 180 (.add 70 (.both (.dup 90 .one) (.add 450 .one)))) (.both (.dup 7 .one) (.add 40 (.both (.dup 14 (.add 520 .one)) (.both (.dup 25 (.add 75 .one)) (.both (.dup 40 .one) (.add 200 (.both (.dup 49 (.add 96 .one)) (.dup 250 .one)))))))))))))))], subDigits 0x15ffe0000000000007dffffffffffffbc00011c1ffffffffeffefbffffffffffffaa00000000000000079ff8bffffffeffffffeffffffffeff840000000503dffefffffffffbc10011c1ffffffebefbffbfffffffbbefbaa01041000000001079ff8bbfffffefffffbfff7fffffeff0040000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000000000000000000000000000000000000000100100000000000000000000000100000000000000000040001000000000000000000000000000000000001100000040000000000000100000050004000040100040000000000441044014500000001000000000000041000000040008000000001100000040000000000000000101010004000001041001001100000000005014540040001000000000040000000000001001000000047bfffffffbf8204010404000543efbee3f1051400101141440501511145045fffbefbffffffef860475105544145145545144140011f0000000000000001000000000000000000000000041040040000000000040040000040000000000000000000000000001001000000007bbfffffbbffffbefffffeeffefeffffffefffbfffefbafffebffbfffbfbffbefbefbfffeffeffffffeeaaebabaaabaebaaaaabfffe4840000004404004100000000000100000010000014104504000004044504104104104000100100000015551554555451555c5144001b7bfffffffaf8204000004110053efbee3e0000000000040401400400040055fffbefbffffffff860475155145555555545545551fffb840000004403dfbfefffbfebea810011c1fffffffbfffbfbfebffbfffbffba40041000000000079fb8aafaabbebaebaabaebbeaa0000eeffffffbffc200010000014157ffeee3a0000000000010001400000000015ababffbfffeffff860474050401510400000411015fee0000000000103dfbeffffbeeffac00411c1fffffffbffbafffebffbfffbfbaa00040040000000079fb8aeaaebaaaaaaaeaaabaaae000484400000050400400000011411410400000000000410050401400400040000410410400000010000001545154055155145154540001f7bfffffffbfbfffefffffffffffeffffffefffffefffbefffffffffbbefbfffeffefbffffffefffffffbafbeebefbfffefb6efeb411feefffffffefc200110000000043ffeee3a1000000410410400000000000405eaafffffffeffff8600744104015004000104110004100fffffffffffffffffffffffffffffffffffffffffff 1544 0x6abffffffbffffbeffffbffffffefefffbefffffefeffaffffbffbfbbaffafaaafeffbffbbfefffffbaefaabbebaebaeaae3baaf4100110000000100004010400010510105000510514115115514515015155554505550004000100000004015055440451455551d4140401f114000004000004000004000000001000400000004100404004004000400405554004400440000000455555555555555555555560⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL69 : Grid := ⟨6, 1222, 3, (0, [0, 1, 2, 4, 5, 6, 13, 14, 24, 31, 34, 35, 49, 53, 55, 59, 62, 63, 74, 80, 95, 104, 125, 134, 143, 161, 174, 188, 191, 209, 223, 239, 242, 251, 255, 279, 299, 314, 335, 349, 359, 377, 383, 399, 404, 431, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(6, (.dup 550 (.dup 275 .one))), (3, (.both (.dup 8 (.both (.dup 16 (.add 3 (.both (.dup 4 .one) (.add 52 .one)))) (.both (.dup 1 (.dup 5 .one)) (.add 26 (.both (.dup 85 .one) (.add 189 .one)))))) (.add 2 (.both (.dup 45 (.add 15 (.both (.dup 225 (.both (.dup 27 .one) (.add 117 .one))) (.add 18 (.dup 24 .one))))) (.both (.dup 30 (.add 37 (.both (.dup 14 .one) (.add 56 (.dup 114 .one))))) (.both (.dup 483 (.both (.dup 18 .one) (.add 186 .one))) (.add 2 (.both (.dup 37 .one) (.add 155 (.both (.dup 96 .one) (.add 260 (.dup 220 .one)))))))))))), (0, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 16 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 49 (.both (.dup 11 (.add 14 .one)) .one))))) (.add 4 (.both (.dup 35 (.both (.dup 17 (.add 23 .one)) .one)) (.add 1 (.both (.dup 10 (.dup 19 .one)) (.add 21 (.both (.dup 5 .one) (.add 57 .one)))))))) (.add 89 (.both (.dup 16 (.add 6 (.both (.dup 32 .one) (.add 104 (.both (.dup 40 .one) (.add 120 (.both (.dup 64 .one) (.add 240 .one)))))))) (.both (.dup 315 (.both (.dup 15 (.add 120 .one)) (.both (.dup 45 .one) (.add 99 (.dup 63 .one))))) (.add 15 (.both (.dup 32 (.add 3 (.dup 52 .one))) (.both (.dup 5 (.add 70 .one)) (.both (.dup 9 (.add 210 .one)) (.both (.dup 18 (.add 45 .one)) (.both (.dup 62 (.add 183 .one)) (.dup 375 .one))))))))))) (.add 629 (.both (.both (.dup 10 .one) (.add 45 (.dup 25 .one))) (.add 210 .one))))), (4, (.both (.both (.both (.dup 1 (.both (.dup 2 (.dup 4 .one)) (.add 8 (.dup 5 .one)))) (.add 11 .one)) (.add 15 (.both (.dup 3 (.add 2 (.both (.dup 1 (.add 6 .one)) (.both (.dup 10 (.add 14 .one)) .one)))) (.both (.dup 4 .one) (.add 24 .one))))) (.add 47 (.both (.both (.dup 6 (.both (.dup 2 .one) (.add 16 (.dup 11 .one)))) (.add 12 (.both (.dup 3 .one) (.add 20 (.both (.dup 4 (.add 16 .one)) .one))))) (.add 57 (.both (.dup 160 (.add 15 (.both (.dup 40 .one) (.add 104 .one)))) (.both (.dup 7 .one) (.add 23 (.both (.dup 12 .one) (.add 47 (.both (.dup 25 .one) (.add 81 .one))))))))))))], subDigits 0x492492490000000000000000000000000800000000000000000000000000000000000000000000000000000000000000800000000000000000004 9724 0x3ffffdffffffffffff7fdffff5ffffffffddfff7fffffffffffffffffffd7ffffffffffff7ffff7ff7fdff7f7ffff75dfdd7b6db60000000000000000000008000000200000000220008000000000000000000020000000000000800008008000080000008a2022808001ffffffffdf7dfff7fdfdff7dffff7ff7fffffffffdf7ffffff7dfdfffffffff7fffffffffff77fffdf5ff7df7ff75f7ff5d7fffff7fdfdffffffdf7dfff7fdfdf77dffffdff7fffffdfffdf7ffffff7dfdf7fffffff7fffffffffff7ffffdf5ff7df7fff5f7ffff7fffbe5b5fffc000020820008020208820000a00800000220028800000082020800000028000000000008800028a088208808a0808a2822849a4bffffffffff7dfff7fdfdff7ffffffff7fffffffffd77ffffff7dfdffffffffdffffffffffff7ffffd77f77ff77ff5f7f7ff7dd7ff7fd2690000000800008000208000000a00000000200028800000082000820000020000000000008800028a088008808a0808a2822849a49fffc000000000000000008000000200000000220008000000000000000000020000000000000800008008000080000008a2022808001fffffffffffffffffffdf7ffffffdffffffffddffdffffffff800000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL66 : Grid := ⟨6, 955, 1, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 80, 83, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 188, 191, 209, 223, 224, 242, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 431, 447, 449, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944]), [(6, (.both (.both (.dup 3 (.both (.dup 2 (.dup 6 .one)) (.add 1 (.both (.dup 10 (.add 13 (.dup 17 .one))) .one)))) (.add 7 (.both (.dup 16 (.both (.dup 8 (.add 32 .one)) (.dup 12 .one))) (.add 8 (.both (.dup 14 .one) (.add 38 .one)))))) (.add 83 (.both (.dup 288 (.add 6 (.both (.dup 8 (.add 126 .one)) (.both (.dup 22 .one) (.add 162 (.dup 228 .one)))))) (.both (.dup 216 (.both (.dup 21 (.add 84 .one)) .one)) (.add 44 (.both (.dup 7 (.dup 432 .one)) (.add 97 (.both (.dup 13 (.add 18 .one)) (.both (.dup 38 (.add 223 .one)) (.both (.dup 55 .one) (.add 415 (.dup 200 .one))))))))))))), (5, (.both (.both (.dup 12 (.add 1 (.both (.dup 6 (.both (.dup 1 .one) (.add 4 (.dup 24 .one)))) (.add 2 (.both (.dup 24 (.dup 56 .one)) (.add 104 .one)))))) (.both (.dup 25 (.add 9 (.both (.dup 11 (.add 35 .one)) (.dup 70 .one)))) (.both (.dup 22 (.add 4 (.dup 85 .one))) (.both (.dup 6 .one) (.add 63 (.dup 62 .one)))))) (.add 127 (.both (.both (.dup 108 (.add 7 (.both (.dup 54 (.add 27 (.dup 216 .one))) (.both (.dup 117 .one) (.add 513 .one))))) (.both (.dup 128 (.both (.dup 32 .one) (.add 64 (.both (.dup 192 .one) (.add 448 .one))))) (.add 12 (.both (.dup 224 (.add 140 (.both (.dup 56 .one) (.add 168 .one)))) (.both (.dup 90 (.add 175 (.dup 315 .one))) (.both (.dup 49 .one) (.add 100 (.both (.dup 147 (.add 180 .one)) .one)))))))) (.add 736 (.both (.dup 32 .one) (.add 81 .one))))))), (0, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 53 (.both (.dup 10 .one) (.add 36 (.dup 72 .one))))))) (.add 4 (.both (.dup 40 (.both (.dup 8 (.add 27 .one)) (.both (.dup 11 .one) (.add 115 (.dup 20 .one))))) (.add 22 (.both (.dup 7 (.add 1 (.dup 100 .one))) (.both (.dup 4 (.add 81 .one)) (.both (.dup 21 (.add 162 .one)) (.dup 54 .one)))))))) (.add 242 (.both (.dup 27 (.both (.dup 45 .one) (.add 135 .one))) (.add 9 (.both (.dup 96 (.add 72 (.both (.dup 12 .one) (.add 60 .one)))) (.both (.dup 4 .one) (.add 28 (.both (.dup 38 (.add 168 .one)) (.both (.dup 40 .one) (.add 80 .one)))))))))) (.add 539 (.both (.both (.dup 7 (.add 20 .one)) (.both (.dup 10 (.add 90 .one)) .one)) (.add 108 (.both (.dup 24 .one) (.add 72 (.both (.dup 42 (.add 48 .one)) (.dup 144 .one)))))))))], subDigits 0x400000000000000000000000000000000000000000000000040040000000000000001405f8000781fd00000000000431ff7ffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffebfa07fff87e02fffffffffffbce009000000000000000000000000000000000200000000000000000001000000000000000000000000000000000200000000000000000000000000000000000000000000001000000000000000000000000000000000000400000000000000001000000000000000000000000200000040040000000000000001405f8000781fd00000000000431ff6fffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffbffbfffffffffffffffebfa07fff87e02fffffffffffbce008000000000000000000000000000000000200400000000000000000000000000000000000000000000000040240000000000000001405f8000781fd00000000000431ff7fffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffe 2356 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000040040000000000000001405f8000781fd00000000000431ff800⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL62 : Grid := ⟨4, 1119, 3, (0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 107, 111, 127, 134, 139, 143, 149, 161, 167, 188, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 377, 399, 404, 447, 449, 479, 485, 511, 524, 539, 559, 566, 575, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119]), [(4, (.both (.both (.dup 14 (.both (.dup 35 (.both (.dup 6 .one) (.add 174 .one))) (.add 1 (.both (.dup 4 (.dup 8 .one)) (.add 16 (.dup 108 .one)))))) (.add 2 (.both (.dup 10 (.add 22 (.both (.dup 5 .one) (.add 55 (.both (.dup 70 .one) (.add 190 (.dup 80 .one))))))) (.both (.dup 120 (.add 5 (.both (.dup 40 .one) (.add 192 .one)))) (.both (.dup 180 (.add 9 (.dup 213 .one))) (.both (.dup 2 .one) (.add 6 (.both (.dup 12 (.add 279 .one)) (.both (.dup 18 .one) (.add 54 .one)))))))))) (.add 511 (.both (.dup 297 (.add 55 (.both (.dup 27 (.add 81 .one)) .one))) (.both (.dup 42 (.add 496 .one)) (.both (.dup 64 (.add 384 .one)) (.both (.dup 128 .one) (.add 298 .one)))))))), (0, (.both (.both (.both (.dup 10 (.add 1 (.both (.dup 2 (.both (.dup 4 .one) (.add 28 .one))) (.add 3 (.both (.dup 20 (.dup 45 .one)) (.add 5 (.both (.dup 36 (.add 44 .one)) .one))))))) (.both (.dup 24 (.add 2 (.both (.dup 18 .one) (.add 45 (.dup 33 .one))))) (.both (.dup 8 (.dup 27 .one)) (.add 6 (.both (.dup 33 (.add 56 .one)) .one))))) (.add 107 (.both (.dup 64 (.add 20 (.both (.dup 32 .one) (.add 88 (.both (.dup 40 .one) (.add 120 (.both (.dup 48 .one) (.add 240 .one)))))))) (.both (.dup 27 (.add 54 (.both (.dup 63 .one) (.add 216 (.dup 162 .one))))) (.both (.dup 54 (.add 18 (.both (.dup 144 .one) (.add 324 .one)))) (.both (.dup 150 (.add 42 (.both (.dup 50 .one) (.add 375 .one)))) (.both (.dup 4 .one) (.add 36 (.both (.dup 31 .one) (.add 416 (.both (.dup 42 (.add 70 .one)) .one))))))))))) (.add 767 (.both (.both (.dup 32 (.dup 96 .one)) (.add 42 .one)) (.add 282 (.dup 30 .one)))))), (1, (.both (.both (.both (.dup 6 (.both (.dup 12 (.add 1 (.both (.dup 1 .one) (.add 4 (.dup 24 .one))))) (.both (.dup 3 .one) (.add 49 (.both (.dup 4 .one) (.add 14 (.dup 11 .one))))))) (.add 4 (.both (.dup 35 (.both (.dup 17 (.add 23 .one)) .one)) (.add 11 (.both (.dup 2 (.add 9 .one)) (.both (.dup 3 (.add 16 .one)) .one)))))) (.add 89 (.both (.dup 30 (.both (.dup 6 .one) (.add 15 .one))) (.add 18 (.both (.dup 4 .one) (.add 20 .one)))))) (.add 139 (.both (.both (.dup 18 (.add 4 (.both (.dup 6 .one) (.add 48 (.both (.dup 78 .one) (.add 168 .one)))))) (.both (.dup 40 (.add 20 (.both (.dup 24 (.add 56 .one)) .one))) (.both (.dup 35 (.dup 175 .one)) (.add 49 (.both (.dup 4 (.add 131 .one)) (.dup 36 .one)))))) (.add 265 (.both (.dup 32 (.add 43 (.both (.dup 96 (.add 320 .one)) (.dup 192 .one)))) (.both (.dup 150 (.add 45 (.both (.dup 75 .one) (.add 450 .one)))) (.both (.dup 54 (.add 171 (.dup 180 .one))) (.both (.dup 12 (.add 15 .one)) (.both (.dup 20 (.add 135 .one)) (.both (.dup 52 (.add 243 .one)) .one)))))))))))], subDigits 0x7fffdffffffffffffffff77ffff7ffffffdfeffffffffffffffefffffffffffffffffffffffffffff7fffffffffffffffffeffffffffffffffefffffffbefdfffffffff8000000000000000000008000000000000000000000000000000000000000000000000000000000008200010000000000000000000000000000000000040000000000000000200000000000000009800008000000201000000000000001000000000000000000000000000008200010000000000001000000000000001000000041020000000000000200000000000000001800008000000201000000000000001000000000000000000000000000008200010000000000001000000000000001000000041020000000007ffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800020000004100000000000104000000040001000000000004000000000000000000001048dffffffdfffeffffffffffffffffffeffffffffffffffffbfffffffffffffffffffffffffffffffff67ffff7ffffffdfeffffffffffffffeffffffffffffffffffffffffffffffdffff 3856 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000001000000000000001000000001000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000008200010000000000001000000000000001000000041000000000007ffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffff800020000004100000000800104000000040001000000000004000000000000000000001048dffffffffffffffffffffffffffffff⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH65 : Grid := ⟨8, 1379, 2, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 286, 297, 319, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682]), [(2, (.both (.both (.dup 192 .one) (.add 288 .one)) (.add 1152 .one))), (8, (.both (.dup 594 (.both (.dup 99 .one) (.add 297 .one))) (.add 396 .one))), (4, (.both (.dup 25 (.both (.dup 50 .one) (.add 125 .one))) (.add 200 (.both (.dup 225 (.dup 75 .one)) (.add 125 .one))))), (7, (.both (.both (.both (.dup 105 (.add 14 (.both (.dup 14 (.dup 49 .one)) (.add 42 (.both (.dup 42 .one) (.add 252 .one)))))) (.both (.dup 28 (.add 7 (.both (.dup 98 (.add 238 .one)) .one))) (.dup 49 .one))) (.add 497 (.dup 21 .one))) (.add 623 (.both (.dup 70 .one) (.add 420 .one))))), (5, (.both (.both (.both (.dup 6 (.add 3 (.both (.dup 9 .one) (.add 18 (.dup 18 .one))))) .one) (.add 57 (.both (.dup 30 (.add 15 (.both (.dup 45 .one) (.add 135 .one)))) (.both (.dup 24 .one) (.add 108 .one))))) (.add 333 (.dup 189 .one)))), (0, (.both (.both (.both (.dup 7 (.both (.dup 14 .one) (.add 28 (.dup 21 .one)))) (.add 63 (.both (.dup 14 .one) (.add 35 .one)))) (.add 133 (.dup 35 .one))) (.add 245 (.both (.dup 28 .one) (.add 98 .one)))))], addDigits 0x5ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7 5792 0x0⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL77 : Grid := ⟨3, 1114, 0, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 404, 431, 447, 485, 503, 511, 575, 599, 629, 639, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1049, 1079]), [(2, (.both (.both (.dup 105 (.both (.dup 14 (.dup 63 .one)) (.add 28 (.both (.dup 28 .one) (.add 70 .one))))) (.add 7 (.dup 28 (.both (.dup 14 .one) (.add 210 .one))))) (.add 273 (.both (.both (.dup 21 (.add 35 (.dup 189 .one))) (.both (.dup 28 (.add 70 (.dup 70 .one))) (.dup 280 .one))) (.add 287 (.both (.dup 378 (.both (.dup 42 (.add 63 .one)) .one)) (.add 133 (.dup 56 (.dup 140 .one))))))))), (0, (.both (.both (.both (.dup 4 (.both (.dup 8 (.dup 14 .one)) (.add 2 (.both (.dup 1 .one) (.add 28 (.both (.dup 32 (.add 76 .one)) .one)))))) (.add 5 (.both (.dup 28 (.both (.dup 35 .one) (.add 93 .one))) (.add 18 (.both (.dup 11 (.add 20 (.dup 19 .one))) (.dup 15 .one)))))) (.add 173 (.both (.dup 14 (.dup 35 .one)) (.add 5 (.both (.dup 20 .one) (.add 45 .one)))))) (.add 268 (.both (.dup 360 (.both (.dup 10 .one) (.add 45 (.both (.dup 45 .one) (.add 165 (.both (.dup 60 .one) (.add 120 .one))))))) (.add 50 (.both (.dup 112 (.both (.dup 48 (.add 80 .one)) (.dup 576 .one))) (.add 30 (.both (.dup 28 (.dup 322 .one)) (.add 70 (.both (.dup 30 (.dup 630 .one)) (.add 105 (.both (.dup 12 (.add 231 .one)) (.both (.dup 51 .one) (.add 275 (.both (.dup 64 .one) (.add 145 (.dup 79 .one))))))))))))))))), (3, (.both (.both (.both (.dup 1 (.both (.dup 4 (.both (.dup 2 .one) (.add 19 .one))) (.add 8 (.both (.dup 5 .one) (.add 18 .one))))) (.add 11 (.both (.dup 2 (.add 4 .one)) .one))) (.add 29 (.both (.dup 6 (.both (.dup 20 (.dup 34 .one)) (.add 12 (.dup 12 .one)))) (.add 2 (.both (.dup 40 (.both (.dup 3 .one) (.add 8 .one))) (.add 13 (.both (.dup 18 .one) (.add 51 .one)))))))) (.add 99 (.both (.both (.dup 40 (.both (.dup 7 (.add 28 .one)) (.both (.dup 16 (.add 100 .one)) (.dup 20 .one)))) (.add 8 (.both (.dup 32 (.add 4 (.dup 80 .one))) (.both (.dup 18 .one) (.add 42 (.both (.dup 36 (.add 39 .one)) .one)))))) (.add 180 (.both (.dup 64 (.add 40 (.both (.dup 16 .one) (.add 128 (.dup 128 .one))))) (.both (.dup 60 (.add 260 (.dup 360 .one))) (.both (.dup 8 .one) (.add 35 (.both (.dup 18 (.add 117 .one)) (.both (.dup 35 .one) (.add 210 (.both (.dup 96 (.add 243 .one)) .one)))))))))))))], addDigits 0x4000300040000100000000000000004000004000004004000000000004001004000100000100000000000000000000000100000000000000000000004 4996 0x100000000000000800101020800000000060220000000000000001060104000000081110021a00040000000200100010022040040041a0400000000000000000000000000000000000020000000400100000000000000000100000004402000010000000000400100000100000000000000010000000000000020000000400100000000000000000100000004402000010000000000400100400000000000010000010030000100410000010080010500420500000000010800004004400100004020012100400104000420000800400120000010410502410400012480c10100430180010004010800014402000100014000410020000004400420000800430120000030410502410420812480c10400410580010804010800014402000100004020412120000870531000829524aa040442202af5ffffffffffffffffbffffffffffffffffffffefffffffbbfdffffeffffffffffbffefffffeffffffffffffffffffffffffffffffdfffffffbffefffffffffffffffffefffffffbbfdffffeffffffffffbffeffbffefffffffffefffffeffcffffeffbefffffefffffffaffbffafffffffffffffffffffbbfffffffbfdffedeffbffeffffffffffffffffffffbfffcfffbfffbeffffffff7ffefeffbdffffbfffffbef3ffffbffffffaffeffbfffefffffefffbfffbdffff7ffbffedffeffefbefafdbefbfffedbff3fffffbefe7ffefffbfffffffefbfdfffffffebfffbeffdfffff7ffefffdf7fffffdfff9fddfffffffffffffdf6f9f6fbeffffff7eeeffd65ffeb7ffffbfdffefefeffddfbffbffbe5f38facefff7d6adb55fbfbbddfd50a000000000000000000⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH77 : Grid := ⟨10, 1478, 0, (12, [0, 143, 286, 429, 715, 858, 1001]), [(5, (.both (.dup 81 .one) (.add 216 .one))), (10, (.both (.dup 528 (.add 88 (.dup 264 .one))) (.both (.dup 176 .one) (.add 1056 (.dup 88 .one))))), (3, (.both (.both (.dup 15 .one) (.add 30 .one)) (.add 180 (.dup 150 .one)))), (1, (.both (.both (.dup 33 (.both (.dup 11 .one) (.add 88 .one))) (.add 22 .one)) (.add 264 .one))), (0, (.both (.both (.dup 22 (.both (.dup 11 (.add 33 .one)) .one)) (.add 77 (.dup 11 .one))) (.add 198 (.dup 44 (.dup 11 .one)))))], addDigits 0x208490921040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001042484909202 12584 0x0⟩


-- Each decision is checked separately by the kernel.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem checkedGrids :
    ((((gridH67.ok = true ∧ (gridH69.ok = true ∧ gridH74.ok = true)) ∧ (gridH68.ok = true ∧ (gridL64.ok = true ∧ gridH76.ok = true))) ∧ ((gridL65.ok = true ∧ (gridH62.ok = true ∧ gridH63.ok = true)) ∧ (gridH66.ok = true ∧ (gridL67.ok = true ∧ gridH64.ok = true)))) ∧ (((gridL68.ok = true ∧ (gridL72.ok = true ∧ gridH72.ok = true)) ∧ (gridL74.ok = true ∧ (gridL63.ok = true ∧ gridL76.ok = true))) ∧ ((gridL69.ok = true ∧ (gridL66.ok = true ∧ gridL62.ok = true)) ∧ (gridH65.ok = true ∧ (gridL77.ok = true ∧ gridH77.ok = true))))) := by
  have hH67 : gridH67.ok = true := by decide +kernel
  have hH69 : gridH69.ok = true := by decide +kernel
  have hH74 : gridH74.ok = true := by decide +kernel
  have hH68 : gridH68.ok = true := by decide +kernel
  have hL64 : gridL64.ok = true := by decide +kernel
  have hH76 : gridH76.ok = true := by decide +kernel
  have hL65 : gridL65.ok = true := by decide +kernel
  have hH62 : gridH62.ok = true := by decide +kernel
  have hH63 : gridH63.ok = true := by decide +kernel
  have hH66 : gridH66.ok = true := by decide +kernel
  have hL67 : gridL67.ok = true := by decide +kernel
  have hH64 : gridH64.ok = true := by decide +kernel
  have hL68 : gridL68.ok = true := by decide +kernel
  have hL72 : gridL72.ok = true := by decide +kernel
  have hH72 : gridH72.ok = true := by decide +kernel
  have hL74 : gridL74.ok = true := by decide +kernel
  have hL63 : gridL63.ok = true := by decide +kernel
  have hL76 : gridL76.ok = true := by decide +kernel
  have hL69 : gridL69.ok = true := by decide +kernel
  have hL66 : gridL66.ok = true := by decide +kernel
  have hL62 : gridL62.ok = true := by decide +kernel
  have hH65 : gridH65.ok = true := by decide +kernel
  have hL77 : gridL77.ok = true := by decide +kernel
  have hH77 : gridH77.ok = true := by decide +kernel
  exact ⟨⟨⟨⟨hH67, ⟨hH69, hH74⟩⟩, ⟨hH68, ⟨hL64, hH76⟩⟩⟩, ⟨⟨hL65, ⟨hH62, hH63⟩⟩, ⟨hH66, ⟨hL67, hH64⟩⟩⟩⟩, ⟨⟨⟨hL68, ⟨hL72, hH72⟩⟩, ⟨hL74, ⟨hL63, hL76⟩⟩⟩, ⟨⟨hL69, ⟨hL66, hL62⟩⟩, ⟨hH65, ⟨hL77, hH77⟩⟩⟩⟩⟩

theorem doneH67 : gridH67.ok = true := checkedGrids.1.1.1.1
theorem doneH69 : gridH69.ok = true := checkedGrids.1.1.1.2.1
theorem doneH74 : gridH74.ok = true := checkedGrids.1.1.1.2.2
theorem doneH68 : gridH68.ok = true := checkedGrids.1.1.2.1
theorem doneL64 : gridL64.ok = true := checkedGrids.1.1.2.2.1
theorem doneH76 : gridH76.ok = true := checkedGrids.1.1.2.2.2
theorem doneL65 : gridL65.ok = true := checkedGrids.1.2.1.1
theorem doneH62 : gridH62.ok = true := checkedGrids.1.2.1.2.1
theorem doneH63 : gridH63.ok = true := checkedGrids.1.2.1.2.2
theorem doneH66 : gridH66.ok = true := checkedGrids.1.2.2.1
theorem doneL67 : gridL67.ok = true := checkedGrids.1.2.2.2.1
theorem doneH64 : gridH64.ok = true := checkedGrids.1.2.2.2.2
theorem doneL68 : gridL68.ok = true := checkedGrids.2.1.1.1
theorem doneL72 : gridL72.ok = true := checkedGrids.2.1.1.2.1
theorem doneH72 : gridH72.ok = true := checkedGrids.2.1.1.2.2
theorem doneL74 : gridL74.ok = true := checkedGrids.2.1.2.1
theorem doneL63 : gridL63.ok = true := checkedGrids.2.1.2.2.1
theorem doneL76 : gridL76.ok = true := checkedGrids.2.1.2.2.2
theorem doneL69 : gridL69.ok = true := checkedGrids.2.2.1.1
theorem doneL66 : gridL66.ok = true := checkedGrids.2.2.1.2.1
theorem doneL62 : gridL62.ok = true := checkedGrids.2.2.1.2.2
theorem doneH65 : gridH65.ok = true := checkedGrids.2.2.2.1
theorem doneL77 : gridL77.ok = true := checkedGrids.2.2.2.2.1
theorem doneH77 : gridH77.ok = true := checkedGrids.2.2.2.2.2

end SunCheck14
end

-- LocalK14R062
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need62 : Fin 14 → ℕ := ![146432, 11, 6237, 1, 5, 27, 1, 1, 27648, 35, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base62 : Fin 14 → ℕ := ![146432, 5940, 6237, 1, 540, 540, 1, 1, 27648, 3780, 1, 17820, 5940, 77220]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels62 : Panels := ⟨1, 540, 790137, [], subDigits 0x1 18684 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffbffffff7dfffffffecffdf6fffffff3fdfdfffffffffff7dfffffffffffffffffffdf6e400000000000000000000000000000200000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1470, 1472, 1476]), (0x100001000000040200000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1465, 1466, 1467, 1468, 1469, 1472, 1473, 1474]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1463, 1466, 1467, 1468, 1469, 1472, 1473, 1474, 1476]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1464, 1465, 1466, 1467, 1468, 1469, 1474, 1475]), (0x8000000000000, [1464, 1466, 1467, 1469, 1470, 1472, 1473, 1474, 1475]), (0x4000000000, [1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474]), (0x8200000000000208000000080002000000000008000000000000000000002091bffffefbfffdffffffffffffdfffffdffffffffdfffffff7dfbfffffffff, [1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1476]), (0x40002000000000000000000000000000000000000000000000000, [1466, 1467, 1468, 1469, 1472, 1473, 1474, 1475, 1476]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000200000000200000000000, [1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474]), (0x1000000000000000000000000000000000000000000000000000000, [1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs62 :
    Inputs 5443200000 840 376 1080000 1549664 3 1 need62 base62 gridL62 gridH62 panels62 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows62 : panels62.ok gridL62.out gridH62.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected62 : Needed14_62 :=
  bands doneL62 doneH62 inputs62 rows62
    (xs := needed14_62) (by decide +kernel)

end SunCheck14
end

-- LocalK14R063
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need63 : Fin 14 → ℕ := ![1001, 2673, 11, 1, 1215, 1, 1, 145152, 1, 5, 243, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base63 : Fin 14 → ℕ := ![1001, 53460, 5940, 1, 4860, 1, 1, 145152, 1, 540, 4860, 5940, 5940, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels63 : Panels := ⟨1, 540, 816480, [], subDigits 0x8 17840 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000, [1512, 1522, 1525, 1526]), (0xfffdfffffff7fffffffffffffff7fffffffffffffffffffffffffffffffffffdffffffffffffffff7dffff7dfffffdf7fdf5d5fff0003e3ffffffffffffdffe00000000, [1518, 1521, 1522, 1524]), (0x200000000000000000000000000000000000200000000000, [1518, 1522, 1523, 1524]), (0x8000000000000000000000000000000000000000000000000, [1518, 1522, 1525, 1526]), (0x8000000000008000000000000000000000000000, [1519, 1520, 1521, 1522, 1524]), (0x8000000000000000000000000000000000000000000000000000000, [1519, 1522, 1523, 1525]), (0x8000000000000000000000000000000000, [1520, 1521, 1522, 1523, 1524]), (0x8000000000000000800000000000000000000000000000000000000000000000000000200000000000200020a22000ff7c1c0000000000000001ffff7fff, [1521, 1522, 1524, 1525]), (0x8000, [1522, 1523, 1524, 1525, 1527])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs63 :
    Inputs 5443200000 840 161 1080000 1742683 0 1 need63 base63 gridL63 gridH63 panels63 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows63 : panels63.ok gridL63.out gridH63.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected63 : Needed14_63 :=
  bands doneL63 doneH63 inputs63 rows63
    (xs := needed14_63) (by decide +kernel)

end SunCheck14
end

-- LocalK14R064
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need64 : Fin 14 → ℕ := ![146432, 11, 22275, 7, 1, 27, 1, 25, 27648, 1, 7, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base64 : Fin 14 → ℕ := ![146432, 6336, 22275, 4032, 1, 1728, 1, 14400, 27648, 1, 4032, 57024, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels64 : Panels := ⟨1, 576, 799776, [], subDigits 0x4 13908 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1390, 1401, 1403, 1408]), (0x100000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1391, 1396, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1396, 1399, 1401, 1406]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1389, 1400, 1402, 1403, 1407]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1391, 1396, 1399, 1401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1396, 1397, 1399, 1401]), (0x20000000000000400000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1390, 1398, 1399, 1400, 1401]), (0x10100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1391, 1395, 1396, 1399, 1401]), (0x10000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1391, 1396, 1397, 1399, 1401]), (0x10000000000000000000800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1396, 1397, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1397, 1399, 1400, 1401]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1392, 1399, 1400, 1401, 1402, 1403]), (0x4000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1393, 1396, 1397, 1399, 1401]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1393, 1399, 1401, 1402, 1406]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1394, 1396, 1397, 1399, 1401]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1394, 1399, 1400, 1401, 1402, 1406]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1396, 1397, 1399, 1400, 1401]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1396, 1398, 1399, 1401, 1406]), (0x4000000000400080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1397, 1398, 1399, 1400, 1401]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1388, 1398, 1399, 1400, 1401, 1402, 1403]), (0x800000000000000000000000000800000000000000100000000000, [1389, 1390, 1392, 1401, 1402, 1403]), (0x800020000000000000800000100000020100000000000000000000000000000, [1389, 1390, 1393, 1398, 1401, 1403]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1389, 1392, 1397, 1399, 1400]), (0x4000000000000000000000000000000000000000000000000000000000000, [1389, 1392, 1401, 1402, 1403, 1406]), (0x20000000000000000000000020000000000020000000000000000000001020000000000000000000000000000020000020000000000000020000000820020000000020100, [1389, 1393, 1398, 1401, 1402, 1406]), (0x20000000000000000000000000000000000000000002000000000000000000000000, [1389, 1393, 1401, 1402, 1404, 1406]), (0x4000000000000000000000020004000000100000000000000000000000001000000100000000000000000000000000000000000000000000100000000000800000000, [1389, 1394, 1399, 1401, 1402, 1406]), (0x800000000000000000000000000000000000000000000080000000000000000000000000000000000, [1389, 1398, 1401, 1402, 1403, 1406]), (0x90000080000000000000, [1389, 1399, 1400, 1401, 1402, 1406]), (0x2000000000000000000000000000000000000000, [1389, 1399, 1401, 1402, 1404, 1406]), (0x400000000000000000000000000000000, [1389, 1401, 1402, 1404, 1406, 1409]), (0x10000000000100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1391, 1393, 1398, 1401, 1403]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1391, 1394, 1399, 1402, 1404]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000, [1390, 1392, 1393, 1398, 1401, 1403]), (0x80000000100000800000000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000100000000, [1390, 1392, 1398, 1399, 1401, 1403]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1392, 1400, 1401, 1402, 1403]), (0x20000000000000000000000000000000000000000000000000000, [1390, 1393, 1397, 1398, 1401, 1403]), (0x10000000000000000000000000000000000000000, [1390, 1393, 1398, 1400, 1401]), (0x100000000000000000000000000000000000000000000000000000000000000000000, [1390, 1394, 1398, 1399, 1401, 1403]), (0x800000000000000000000000000000000000000000000000000000800000000000000000000000000000000000, [1390, 1394, 1399, 1401, 1402, 1403]), (0x400000000000000000000000000000000000000000008002000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1398, 1399, 1401, 1403]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1398, 1400, 1401, 1403]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1395, 1400, 1402, 1403, 1407]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1396, 1398, 1399, 1401, 1403]), (0x2000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1399, 1400, 1401, 1402]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1399, 1401, 1402, 1403]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1398, 1401, 1403, 1404, 1408]), (0x80400004000000000000000001000000000000000000008000000000000000000020000004000000004000000000000000000000000000000000, [1390, 1399, 1400, 1401, 1402, 1403]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1390, 1400, 1401, 1402, 1403, 1404, 1405]), (0x100000000000000000010000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1394, 1399, 1402, 1404]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1394, 1401, 1402, 1405, 1406]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1392, 1395, 1401, 1402, 1405, 1406]), (0x10, [1391, 1393, 1395, 1400, 1402, 1403, 1404]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1393, 1399, 1400, 1402, 1404]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000, [1391, 1393, 1401, 1402, 1404, 1406]), (0x10000000000000000000000000000000000000000000000000000, [1391, 1394, 1395, 1396, 1399, 1401]), (0x400000000000000000000000000000000000000000000000000, [1391, 1394, 1399, 1400, 1402, 1404]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1394, 1399, 1401, 1402]), (0x20000000000000000010000000000000000010000000000000000000000020000000000100000400000000000000004000100000000010000000000000, [1391, 1394, 1399, 1401, 1402, 1406]), (0x100000800000000000000000004000000000024000000004000000000000000400800000000000000000010008010400000000000100000000000000000000000000000000000, [1391, 1395, 1399, 1401, 1402, 1406]), (0x8000000000000000000000000000000000000000000000, [1391, 1395, 1401, 1402, 1405, 1406, 1407]), (0x400000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000, [1391, 1396, 1399, 1401, 1402, 1406]), (0x800000, [1391, 1396, 1401, 1402, 1405, 1406, 1407]), (0x400000000000000000000000000000000000000000000000000000000000, [1391, 1398, 1399, 1400, 1402, 1404]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [1391, 1399, 1401, 1402, 1403, 1406]), (0x20000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000, [1392, 1393, 1396, 1401, 1404, 1406]), (0x10000000000200000000000000200000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1395, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000008000000200000000000000000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1396, 1399, 1401, 1402, 1406]), (0x100000000000000000000000000000000000000000000000000000, [1392, 1394, 1397, 1399, 1401, 1402, 1406]), (0x400000000000000000000, [1392, 1394, 1397, 1399, 1401, 1406, 1408]), (0x20000000000000000000, [1392, 1394, 1397, 1401, 1402, 1405, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1399, 1400, 1401, 1402, 1406]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1392, 1394, 1401, 1403, 1405, 1406]), (0x208000000002000020000004004000000000000000040200000000000000000010000000000000000000000000400000000000000400000000000000000000010000000000080000, [1392, 1395, 1399, 1401, 1402, 1406]), (0x4000000000000000000000000000000000000000, [1392, 1396, 1400, 1402, 1403, 1407]), (0x10000000000, [1392, 1396, 1401, 1404, 1405, 1409]), (0x4, [1392, 1397, 1400, 1401, 1402, 1405, 1406]), (0x800000000000000000000000000000000000000000000000000000000, [1392, 1397, 1400, 1402, 1403, 1407]), (0x400000000000000000000000000000000000, [1392, 1397, 1400, 1403, 1405, 1407]), (0x40200008000000000000000000000000000000200000008000000000000080000100004000000000000000000000000000000000000000000000800400004000, [1392, 1399, 1401, 1402, 1403, 1406]), (0x8000000000000000000100000000000000000000000000000000000000002800000000000000002000020000000000000000000001000000000000020000000, [1393, 1394, 1396, 1401, 1404, 1406]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1394, 1397, 1398, 1399, 1402, 1404]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1394, 1400, 1401, 1402, 1405, 1407]), (0x2000000000000000000, [1393, 1395, 1396, 1400, 1402, 1403, 1407]), (0x1000000000000000000000000000000000000, [1393, 1395, 1396, 1400, 1403, 1404, 1405]), (0x100000000000000000000000000002000000000000000000000000002000000000000000, [1393, 1395, 1396, 1401, 1404, 1406]), (0x40000, [1393, 1395, 1397, 1401, 1402, 1406, 1408]), (0x100000002201000202030102020020810002038000000002000002000200130000100410032810000002110202002004002001100022030002830401000000040900020013100800, [1393, 1395, 1398, 1401, 1402, 1406]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1395, 1400, 1401, 1403, 1405, 1406, 1407]), (0x10002000000000200000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000, [1393, 1395, 1401, 1402, 1404, 1406]), (0x10000000000000000000000000000000000000100000000000000000000000000020000000001000000100100000000000000000000000000000000000000000000, [1393, 1396, 1397, 1400, 1401, 1408]), (0x1000001000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1398, 1400, 1401, 1406]), (0x810004020000800000000000000001008000008010000800000000000004000010220200000000000000020004a01210010000000008000000104014000100000000000000400, [1393, 1396, 1398, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1398, 1401, 1405, 1406]), (0x4000000, [1393, 1396, 1398, 1402, 1403, 1407, 1409]), (0x40004000000000000000000000000001000000000000000000000000000, [1393, 1396, 1400, 1401, 1404, 1406]), (0x400000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1400, 1402, 1403, 1407]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1396, 1401, 1402, 1404, 1406]), (0x40000000008000000000000000000000000000000000010000010000008001000000008000000000000000000000000800008000004000000000010000000000000000000000000, [1393, 1397, 1398, 1401, 1402, 1406]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1397, 1400, 1402, 1405, 1407]), (0x800000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000, [1393, 1397, 1401, 1402, 1404, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1397, 1402, 1403, 1404, 1406, 1407]), (0x180000000000000800000108004000000000000000008a000000000000000000000000000000000000000000000000000000000400000, [1393, 1398, 1399, 1401, 1402, 1406]), (0x800000000000000000000000000000000, [1393, 1398, 1400, 1401, 1402, 1406]), (0x8000000000000000000001000000000000000000000000000000000000000000000000040000000000000010000000000000000000000000000000000000, [1393, 1398, 1401, 1403, 1404, 1406]), (0x40000000000000000000000000000000000000, [1393, 1399, 1400, 1402, 1404, 1405, 1407]), (0x40000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000, [1393, 1399, 1400, 1403, 1404, 1405, 1407]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1399, 1401, 1403, 1404, 1406]), (0x40000000000000000000000000000000, [1393, 1400, 1402, 1403, 1404, 1407]), (0x1000000000400000000000000000000000002000000010000000000000000000000000000000200000000000000000000000000000000000008800000000000000000000023, [1394, 1395, 1398, 1399, 1401, 1402, 1406]), (0x200000002000000000000000000000000000000000000000000400000000000000000000200000000000000000000000000200000000000000000004000000000000000200, [1394, 1395, 1399, 1401, 1402, 1404, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1395, 1400, 1401, 1402, 1405, 1407]), (0x100000000000000000000000000000000, [1394, 1396, 1397, 1398, 1401, 1409]), (0x200000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000004000000000000000000200000000000000204000000000, [1394, 1396, 1398, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000040000000000000000000000000000200000000000008, [1394, 1396, 1399, 1401, 1402, 1404, 1406]), (0x200140600000000000000000020000000800000200000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1396, 1399, 1402, 1403, 1407]), (0x8000000000400000000000000080000000000000004000000000000000000000000000000000000000000000000000000000000000000000008000, [1394, 1397, 1398, 1399, 1401, 1402, 1406]), (0x1000000000000000000000000000000000000000000000000000, [1394, 1397, 1398, 1401, 1402, 1405]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000, [1394, 1397, 1399, 1401, 1402, 1404, 1406]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1397, 1399, 1402, 1403, 1407]), (0x2000080000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1399, 1400, 1401, 1402, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1399, 1402, 1403, 1407]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, [1394, 1398, 1401, 1403, 1405, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000, [1394, 1399, 1400, 1401, 1402, 1404, 1406]), (0x200000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000008000000000000000, [1394, 1401, 1402, 1405, 1406, 1407]), (0x40040000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1401, 1403, 1404, 1405, 1406]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1396, 1399, 1400, 1402, 1403, 1407]), (0x400000000000, [1395, 1397, 1399, 1400, 1402, 1403, 1407]), (0xc000000000000000000040000000000000000200001000000000040000600002000400200000400082400000000000200401000000200000000080200000000040000010000, [1395, 1398, 1399, 1401, 1402, 1406]), (0x10000000000000000000000000000000, [1395, 1399, 1400, 1401, 1402, 1405, 1407]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1399, 1400, 1401, 1402, 1406, 1407]), (0x8000080000000000001000000000000000400000000000000000200000080000000000040000000008000000000000000000040000000000000000000000001008001000, [1395, 1399, 1401, 1402, 1404, 1406]), (0x1080000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000, [1395, 1400, 1401, 1402, 1405, 1406, 1407]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1400, 1401, 1403, 1404, 1405, 1406]), (0x80000000, [1395, 1400, 1402, 1403, 1404, 1405, 1407]), (0x1000000000000000000000000000000000040000000000000000000000000000000000400000200000000, [1395, 1401, 1403, 1405, 1406, 1408]), (0x4000000000000000000000000000000000000000000000000000000000000000000200000000000000000, [1396, 1397, 1399, 1400, 1401, 1408]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1397, 1400, 1401, 1403, 1408]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1398, 1399, 1401, 1402, 1404, 1406]), (0x1000000200000000000000000000000, [1396, 1398, 1401, 1404, 1405, 1409]), (0x2000000000000000000000000000000000, [1396, 1399, 1400, 1402, 1403, 1407]), (0x8000000000000000000000000000000, [1396, 1399, 1401, 1404, 1405, 1409]), (0x40000000000000000000000000000000000000000, [1396, 1400, 1401, 1402, 1405, 1406, 1407]), (0x2000000000000000000000, [1396, 1400, 1402, 1403, 1405, 1407]), (0x2000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1396, 1401, 1402, 1404, 1405, 1406, 1407]), (0x10000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000, [1397, 1398, 1400, 1401, 1402, 1405]), (0x800000000000000000000000000000000000000000, [1397, 1398, 1400, 1401, 1402, 1405, 1406]), (0x80000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000, [1397, 1399, 1401, 1402, 1404, 1406]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1397, 1400, 1401, 1402, 1404, 1405, 1406]), (0x40000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000, [1397, 1401, 1402, 1404, 1405, 1406, 1407]), (0x40000000000000000000000000000000000000000000000000000000000000, [1397, 1402, 1403, 1405, 1406, 1407, 1408]), (0x400004000000044000000001080000c000100008a00000040000000000208200000008000c000000008040200008000000088000201004080000008000005004082000000000, [1398, 1399, 1401, 1402, 1403, 1406]), (0x2000000004000000080000000000000000800000000000000000000000000040080000000000000201080080080001080200000000000208040000000000009000000202040, [1398, 1401, 1402, 1403, 1405, 1406]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1400, 1401, 1402, 1403, 1406, 1407]), (0x400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1400, 1402, 1403, 1404, 1407]), (0x2000400080000000080040000000000000000000000008000000000800000000001040000000000008000000000000080000000000000000042000000000000000000000000080, [1399, 1401, 1402, 1403, 1404, 1406]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000, [1399, 1402, 1403, 1404, 1406, 1407]), (0x80000000000000000, [1400, 1401, 1402, 1403, 1404, 1405, 1406]), (0x8000000000000000000, [1400, 1402, 1403, 1404, 1405, 1407]), (0x80000000000000000000000000, [1400, 1403, 1404, 1405, 1407, 1408]), (0x8000000000000000000000000000000000000, [1401, 1402, 1403, 1404, 1405, 1406, 1407]), (0x40000000000000000000000, [1401, 1402, 1404, 1405, 1406, 1407, 1409]), (0x1000000000000000000, [1401, 1402, 1404, 1405, 1406, 1409]), (0x40000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000840000002000040000000, [1401, 1403, 1404, 1405, 1406, 1408])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs64 :
    Inputs 5443200000 840 88 1080000 1066368 4 1 need64 base64 gridL64 gridH64 panels64 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows64 : panels64.ok gridL64.out gridH64.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected64 : Needed14_64 :=
  bands doneL64 doneH64 inputs64 rows64
    (xs := needed14_64) (by decide +kernel)

end SunCheck14
end

-- LocalK14R065
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need65 : Fin 14 → ℕ := ![143, 11, 22275, 7, 1, 27648, 1, 25, 27, 1, 7, 891, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base65 : Fin 14 → ℕ := ![143, 6336, 22275, 4032, 1, 27648, 1, 14400, 1728, 1, 4032, 57024, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels65 : Panels := ⟨1, 576, 794304, [], addDigits 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 7184 0x0, [(0x1010004000080000004000005000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1380]), (0x80400090000000400410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1381]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1382]), (0x40000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1383]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1386]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1390]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1379, 1392]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019400044c000084000011084, [1380, 1381]), (0x202000000200000080000000, [1380, 1382]), (0x44100000, [1380, 1383]), (0x80000000000000001000000000, [1380, 1384]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000200000000000000000, [1380, 1385]), (0x400000000000000, [1380, 1386]), (0x40000000000001000000000000000000000000, [1380, 1387]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1380, 1388]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000041000400080010040008000000000000000000000, [1381, 1382]), (0x10000000000000000000000000000000000000001000000000000000000, [1381, 1383]), (0x2000000000000000000000000000000400000010040000000000000000000400400000000000000000000000, [1381, 1384]), (0x10000000000000000000000000000000000000000000000000400000001000000000000400000000000400000000000000000000000000000000000000100000000000000, [1381, 1385]), (0x400000000000000000000000000000000010400000000000, [1381, 1386]), (0x10000000010000000010000000000000000000000000, [1381, 1387]), (0x400000000000000000000000000000000000000000000000000000000000000000000000, [1381, 1388]), (0x10000000000000000000000000000000000000000000000000000000000000000000, [1381, 1389]), (0x10000000000000000000000000000000, [1381, 1390]), (0x10000000000000000000000000000000000000000000000, [1381, 1392]), (0x40000000000000000000000000000000000000000000, [1381, 1393]), (0x1000000000000000000000000000000000000000000000000000, [1381, 1394]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000081000000000008, [1382, 1383]), (0x400000000000000000000080000000000000000000, [1382, 1384]), (0x40000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000, [1382, 1385]), (0x10, [1382, 1386]), (0x40000000000000000000000000000000, [1382, 1388]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1382, 1393]), (0x2000000000000000000000000000000000040000000000000000000000100000400000, [1383, 1384]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1383, 1385]), (0x1000000000000000000000000000000000000, [1383, 1387]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1384, 1385]), (0x400000000000000000000000000000000000000000000000000000000000000000000, [1384, 1388]), (0x1000000000000000000000000000000000000000000000000000000000000000000, [1384, 1389]), (0x10000000, [1384, 1390]), (0x400000000000040000000000001000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000, [1385, 1386]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1388]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1390]), (0x400000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1392]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1398]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1385, 1399]), (0x40000000000000000000000, [1386, 1387]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1387, 1388]), (0x1000000010000000000000000000, [1387, 1389]), (0x1000000000000000000000000000000, [1387, 1390]), (0x1000000000000000000000000000000000000000000000, [1387, 1392]), (0x40000000000000000000000000000000000000000000000000000000000010000000000040000, [1388, 1389]), (0x40000000000000000000, [1388, 1390]), (0x40000000000000000000000000000, [1388, 1396]), (0xbaebafbebfefb3ff3fbb3b6ffbabeebbebefefefffbeffafbffbffffdbffbffffefbffffbfcbeebffbfffefbffb7efefbaefafbbefbebaff2ebaab2e820f2e9a386ea7af2aaaef63, [1391]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1393, 1395]), (0x1000000, [1395, 1396])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs65 :
    Inputs 5443200000 840 403 1080000 2890365 0 1 need65 base65 gridL65 gridH65 panels65 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows65 : panels65.ok gridL65.out gridH65.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected65 : Needed14_65 :=
  bands doneL65 doneH65 inputs65 rows65
    (xs := needed14_65) (by decide +kernel)

end SunCheck14
end

-- LocalK14R066
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need66 : Fin 14 → ℕ := ![1001, 275, 891, 1, 1, 27648, 25, 7, 27, 1, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base66 : Fin 14 → ℕ := ![1001, 29700, 17820, 1, 1, 27648, 2700, 3780, 540, 1, 1, 89100, 5940, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels66 : Panels := ⟨1, 540, 757245, [], subDigits 0x1 15732 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffdffffffffffffffffffffffffbffffff7fb7fffffffffffffffd7f40ffff0fc05fffffffffff79c0100000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1406, 1408, 1409, 1412]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1406, 1408, 1410, 1411, 1412]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1404, 1405, 1407, 1408, 1409, 1411, 1412]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1402, 1403, 1405, 1406, 1408, 1409, 1410, 1412]), (0x8008000000000000000280bf0000f03fa00000000000863fedfffffffffffffffffffffffffffffffffbff7ffffff, [1403, 1404, 1405, 1406, 1407, 1409, 1410, 1413]), (0x20000000000000000000000000000000000000000000, [1403, 1404, 1405, 1406, 1407, 1409, 1411, 1412, 1413]), (0x4000000000, [1403, 1404, 1405, 1406, 1408, 1409, 1410, 1412, 1413]), (0x8000000, [1404, 1405, 1406, 1407, 1408, 1410, 1411, 1414])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs66 :
    Inputs 5443200000 840 259 1080000 3205582 3 1 need66 base66 gridL66 gridH66 panels66 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows66 : panels66.ok gridL66.out gridH66.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected66 : Needed14_66 :=
  bands doneL66 doneH66 inputs66 rows66
    (xs := needed14_66) (by decide +kernel)

end SunCheck14
end

-- LocalK14R067
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need67 : Fin 14 → ℕ := ![143, 1925, 891, 1, 1, 27648, 25, 1, 189, 1, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base67 : Fin 14 → ℕ := ![61776, 1925, 14256, 1, 1, 27648, 10800, 1, 3024, 432, 1, 22275, 4752, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels67 : Panels := ⟨1, 432, 3900, [], subDigits 0x8 18216 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 16, 20, 25]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 13, 16, 20, 21, 25, 27]), (0x935d34d34934d34d34d34934d34934d34d34d34d34d34d34d24924924d2492492492596d96db25965965965b65865820924924920000, [9, 10, 13, 14, 15, 17, 18, 22]), (0x80400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 15, 16, 17, 18, 20]), (0x400002000000002000000000000400000000000000000000000000000000000000000000000040000000000000000000000000000000, [9, 11, 12, 13, 15, 17, 18, 20, 28]), (0x80000000000000000000000000000000000000000000000000000000200008000000008049249000000000, [9, 11, 12, 14, 15, 18, 19, 22]), (0x2000000000000000000000000000000000000000000000000000, [9, 11, 12, 15, 16, 17, 18, 25, 28]), (0x8000000000000000000000000000000, [9, 11, 12, 16, 17, 18, 20, 24, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000, [9, 11, 13, 15, 18, 19, 22, 26]), (0x2000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 15, 16, 18, 20, 23]), (0x2000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 15, 18, 19, 20, 23, 28]), (0x80000000000000000000000000000000000000000000000200008008000000000000000000, [9, 13, 14, 15, 17, 18, 20, 22]), (0x200000000000000000, [9, 13, 14, 16, 18, 20, 21, 22, 23, 25]), (0x200000000000000000000000000000000000, [9, 13, 14, 18, 20, 22, 25, 27]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 17, 18, 20, 21]), (0x2002000000000000000000000000000, [10, 11, 12, 13, 14, 17, 18, 20, 21, 23]), (0x8080000000000000000000080000000000000000000000000000000200000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 28]), (0x2000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 18, 21, 25]), (0x2000000080000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 17, 19, 24]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 18, 19, 21, 25]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 14, 16, 17, 18, 21, 23, 25]), (0x2000000000000, [10, 12, 13, 14, 16, 17, 18, 19, 21]), (0x2000000000, [10, 12, 13, 14, 16, 17, 18, 21, 22, 27]), (0x2000000000000000000000000000000000000000, [10, 12, 13, 14, 16, 17, 20, 21, 27]), (0x200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 12, 13, 17, 18, 19, 20, 21, 23]), (0x80000000000000000000000000000000000080080000000000000000000002, [10, 12, 14, 15, 17, 18, 19, 21, 23]), (0x80000000000000000000000000000000000000000000000000000, [10, 12, 14, 18, 19, 20, 21, 22, 25, 29]), (0x2000000000000000000000000000000000000000200000000000000, [10, 13, 14, 15, 18, 19, 21, 22, 27]), (0x8000000000000000000000000000, [10, 13, 14, 16, 18, 19, 21, 26, 27]), (0x8200000000000000000000000000000000000000000000000008000080000000000000000000000000000000000200, [11, 12, 13, 14, 15, 16, 17, 18, 19, 20]), (0x200000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 21, 22, 24, 26]), (0x2000000000000000000000000000000000000000000082000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 18, 19, 22, 27]), (0x400000000000000000000000000000000000000000000000, [11, 12, 13, 14, 16, 17, 18, 21, 22, 25]), (0x2000000000000000000000000000000000, [11, 12, 13, 14, 18, 19, 20, 22, 27]), (0x200000000000000000200000000000000000000000000200000000000000000000000000000000000000000000002200000, [11, 12, 13, 15, 17, 18, 19, 20, 28]), (0x80000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 15, 17, 18, 20, 21, 28]), (0x80000000000, [11, 12, 13, 16, 17, 18, 19, 22, 23, 24]), (0x80000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 16, 18, 23, 24, 25, 28]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 18, 21, 22, 25]), (0x402492490c904104104944b2490492410490492412490432536514510532594516d04124904904104104104125105944104d945dd75, [11, 12, 14, 15, 17, 18, 19, 22]), (0x8000080000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 18, 19, 22, 24]), (0x200000000000000000080000000000000000000000000000000000000080000200080002000000000080000, [11, 12, 14, 15, 17, 18, 22, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 22, 24, 26]), (0x8000000000000000000000000000000000080000000000000000, [11, 12, 14, 17, 18, 21, 25, 28]), (0x80000000000000000000000000000000000000000000000000000000000, [11, 12, 16, 17, 18, 19, 22, 24, 25]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 14, 16, 17, 21, 24, 28]), (0x200000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000, [11, 13, 15, 16, 17, 18, 19, 20, 24]), (0x2000, [11, 13, 15, 16, 17, 21, 24, 28, 29]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 15, 17, 19, 20, 24, 28]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 13, 16, 18, 20, 23, 24, 25]), (0x2000000000000000000000, [11, 13, 16, 20, 21, 24, 25, 26]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 15, 16, 17, 19, 20, 24, 26, 27]), (0x200000008000000000000000000000000000000000000000000000000000000, [11, 16, 17, 19, 22, 23, 24, 27, 28]), (0x8, [12, 13, 14, 18, 20, 21, 22, 25, 27]), (0x200000000, [12, 13, 15, 16, 17, 18, 19, 20, 23]), (0x200000000000008000080000000000002000000000000000002000000000000000000000080, [12, 13, 15, 16, 18, 19, 20, 21, 23, 25]), (0x8000000000000000000000000000000000000000, [12, 13, 15, 16, 19, 20, 23, 24, 25, 26]), (0x8000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 16, 18, 20, 21, 25, 29]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 14, 17, 18, 20, 21, 22, 25, 27]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 16, 17, 18, 20, 21, 25, 27, 28])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs67 :
    Inputs 5443200000 840 139 1080000 2467246 3 0 need67 base67 gridL67 gridH67 panels67 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows67 : panels67.ok gridL67.out gridH67.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected67 : Needed14_67 :=
  bands doneL67 doneH67 inputs67 rows67
    (xs := needed14_67) (by decide +kernel)

end SunCheck14
end

-- LocalK14R068
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need68 : Fin 14 → ℕ := ![143, 275, 6237, 1, 1, 27648, 25, 1, 27, 7, 1, 22275, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base68 : Fin 14 → ℕ := ![61776, 275, 99792, 1, 1, 27648, 10800, 1, 432, 3024, 1, 22275, 4752, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels68 : Panels := ⟨1, 432, 1222, [], subDigits 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000001fffffffffffffffffffffffffffff000003fffffffffffffff7fffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 15132 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]), (0x20000000000000000000000020008020800202200200220a080000200000000000080000000000820000002080008000000002, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24]), (0x117fffffffff7ff7c77ff00020200082200000020000000200002000000000000000000000000000000000200000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26]), (0x80000080000000008000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25]), (0x80000000000000000000000080000000000000080000000000000000000000000000000000000080000000000000000000002000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27]), (0x80000000000000000000000200000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27]), (0x2000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27]), (0x80000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27]), (0x2000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27]), (0xf7fd7fd6c80000000000000180007ddddd77d75dfdf5dfddf7ddf5d77ff5dffffffffdffd7fffff7df7d7dffffffdd7ff77fffffdff5, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27]), (0x80000000008, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28]), (0x80200080000000000000082000002000000000000000000000000008008000000000200000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs68 :
    Inputs 5443200000 840 19 1080000 2639260 1 0 need68 base68 gridL68 gridH68 panels68 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows68 : panels68.ok gridL68.out gridH68.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected68 : Needed14_68 :=
  bands doneL68 doneH68 inputs68 rows68
    (xs := needed14_68) (by decide +kernel)

end SunCheck14
end

-- LocalK14R069
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need69 : Fin 14 → ℕ := ![143, 11, 22275, 1, 7, 27648, 1, 25, 27, 1, 1, 6237, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base69 : Fin 14 → ℕ := ![61776, 4752, 22275, 1, 3024, 27648, 1, 10800, 432, 1, 1, 99792, 275, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels69 : Panels := ⟨1, 432, 3666, [], subDigits 0x1 14552 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000000000000000000008000000020000000000000000000000000000000000000000000000000000000000000, [8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000, [8, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x2000000080000000080000000000000000000000000000000000000000000000000000000000000000000000000, [8, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000008000200000000200000000000000000000008000000000000000000000000000000000000000000000000000008000, [9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0xfffff7df7ffdff7f7ddf7fffd7fdffffff77ff5dffffffdf7f7df7fffff5fffffffffffddffff5d7ddf7ddfdd7dfdd75f75ed96d0000, [9, 10, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000008000000000000000000000000000000000000002000000000000000000000008000000000000000000000000, [9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200002000000000000000000000000000200000000800000000000000000000002000008200200200028200002000002000000, [9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x8000000000000000000000000000000000000000000000000000000, [9, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x80000000000000000000000000000, [9, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x104920000, [9, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32]), (0x200000000000000000000000000000000000000000000000000000000, [9, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200000000000000000000000000000000000000000000000000000000000000200000000000000000000, [9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]), (0x200000000000000000000800000000000000000200200002000000200008a00000365b, [11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x200000000000000000000288000000000080, [14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]), (0x20004924, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs69 :
    Inputs 5443200000 840 283 1080000 3283350 3 0 need69 base69 gridL69 gridH69 panels69 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows69 : panels69.ok gridL69.out gridH69.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected69 : Needed14_69 :=
  bands doneL69 doneH69 inputs69 rows69
    (xs := needed14_69) (by decide +kernel)

end SunCheck14
end

-- LocalK14R072
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need72 : Fin 14 → ℕ := ![146432, 11, 155925, 1, 1, 27, 1, 25, 27648, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base72 : Fin 14 → ℕ := ![146432, 4752, 155925, 1, 1, 432, 1, 10800, 27648, 3024, 1, 14256, 275, 61776]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels72 : Panels := ⟨1, 432, 656796, [], subDigits 0x2 18756 0x6000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffefffffbffefffffffffeffffffffffffffffffffffffbfffffffefffbeffaffbfbffbffbffbefffffffffffbfffffeffeffbfffff, [1521, 1522, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x4000000010000000100404000004004100000000000400000000000400000, [1521, 1524, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x100000400100000000010000000000000000000000000000000000004100000000004000000000000000000000000100100000000, [1522, 1523, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540]), (0x400000000000000000000000000000000000000000000, [1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs72 :
    Inputs 5443200000 840 208 1080000 1605989 3 1 need72 base72 gridL72 gridH72 panels72 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows72 : panels72.ok gridL72.out gridH72.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected72 : Needed14_72 :=
  bands doneL72 doneH72 inputs72 rows72
    (xs := needed14_72) (by decide +kernel)

end SunCheck14
end

-- LocalK14R074
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need74 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 193536, 1, 1, 27, 5, 1, 891, 77, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base74 : Fin 14 → ℕ := ![143, 11, 14256, 1, 2160, 193536, 1, 2, 432, 2160, 4, 14256, 33264, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels74 : Panels := ⟨1, 432, 1344421, [], subDigits 0x1 18460 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs74 :
    Inputs 5443200000 840 331 1080000 3487365 0 2 need74 base74 gridL74 gridH74 panels74 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows74 : panels74.ok gridL74.out gridH74.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected74 : Needed14_74 :=
  bands doneL74 doneH74 inputs74 rows74
    (xs := needed14_74) (by decide +kernel)

end SunCheck14
end

-- LocalK14R076
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need76 : Fin 14 → ℕ := ![143, 11, 22275, 1, 1, 193536, 1, 25, 27, 1, 1, 891, 1925, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base76 : Fin 14 → ℕ := ![61776, 4752, 22275, 1, 1, 193536, 1, 10800, 432, 432, 1, 14256, 1925, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels76 : Panels := ⟨1, 432, 3900, [], subDigits 0x4 14904 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x840000000400000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 17, 18, 20, 28]), (0x100000000000000000000000000000000, [9, 10, 11, 12, 13, 15, 17, 19, 20, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 11, 12, 13, 18, 20, 22, 29]), (0x6abfffffbaf8200000000000043efaee3a0000000000000000000000000005aaabefbbffabfef8600300000000000000000000000000, [9, 10, 12, 13, 14, 17, 19, 21, 23]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 13, 15, 17, 20, 21, 29]), (0x4004000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 16, 17, 21, 28, 29]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 10, 12, 14, 15, 18, 19, 28, 29]), (0x3dfbeefbfbeebaa800011c0efaebeeaeeaaebaeafeaeaaaabaa00000000000000079fb8aaaaaaaaaaaaaaaaa2aaaa0000, [9, 10, 12, 14, 16, 18, 21, 28, 29]), (0x100000000000000000100000000000000000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 15, 17, 18, 20, 24, 28]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [9, 11, 12, 13, 16, 18, 20, 23, 28, 29]), (0x100000000000000000000000000000000000000000000000, [9, 11, 12, 14, 17, 18, 19, 20, 21, 24]), (0x10000000000000044100000000000000000000000000000000000000000800000000, [9, 11, 12, 16, 18, 20, 21, 25, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 14, 15, 16, 17, 21, 25]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 13, 14, 16, 17, 21, 23, 28, 29]), (0x4000000000000004000000000000000000000000000000000000000000000000, [9, 12, 13, 18, 20, 22, 25, 29]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 16, 17, 21, 23, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 16, 17, 21, 23, 28, 29]), (0x10000000000000000000000010000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 17, 19, 24, 26, 28, 29]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 15, 17, 19, 25, 26, 28, 29]), (0x400000400000000100510001011010401011111050000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 21, 23, 28, 29]), (0x100000000100000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 21, 24, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000, [9, 12, 14, 16, 18, 23, 25, 28, 29]), (0x4000000000000000000000000000, [9, 12, 14, 17, 19, 21, 23, 28, 29]), (0x100000000000000000000000000000000000, [9, 12, 14, 19, 20, 23, 24, 25, 26]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 13, 14, 15, 17, 19, 23, 27]), (0x400440000000440000001000000000000000000, [10, 11, 12, 13, 14, 17, 19, 21, 23]), (0x4000000, [10, 11, 12, 14, 15, 18, 19, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 19, 21, 23, 28, 29]), (0x10bee0, [10, 11, 12, 17, 19, 21, 28, 29, 30]), (0x4000000000000000000000000000000000000000000, [10, 12, 13, 14, 15, 16, 18, 20, 24, 27, 28]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 12, 13, 14, 18, 19, 20, 23, 24, 25]), (0x100, [10, 12, 13, 14, 19, 21, 23, 30]), (0x100014004000004010000000, [10, 12, 13, 17, 18, 19, 20, 28, 29]), (0x100000000000000, [10, 12, 14, 15, 18, 19, 21, 28, 29]), (0x10000, [10, 12, 14, 17, 19, 21, 28, 29, 30]), (0x100000000000000000000, [10, 12, 15, 16, 18, 20, 21, 25, 28, 29]), (0x400000100000000000000000, [10, 12, 15, 17, 18, 19, 20, 28, 29]), (0x40000, [10, 12, 16, 17, 20, 21, 28, 29, 30]), (0x4000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 18, 19, 20, 22, 23]), (0x4000000000000000000000, [11, 12, 13, 16, 17, 21, 23, 25, 28, 29]), (0x100000000000, [11, 12, 13, 18, 20, 21, 22, 24, 28]), (0x4, [11, 12, 14, 15, 16, 21, 23, 24, 28, 29]), (0x4000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 17, 19, 23, 28, 29]), (0x400000000000000000000000000000040000000400040000000000000000000000001105144045145145144140001b, [11, 12, 14, 15, 19, 20, 23, 28, 29]), (0x110000000000000000000000000001000400000000000000000000000000401450000000000000000000000000000000000000000000, [11, 12, 14, 19, 21, 23, 24, 25]), (0x100000000000000000000000000000000000000000000, [11, 12, 15, 17, 19, 20, 23, 28]), (0x100000000000000000000000000000000000000000000000000000000000000000, [11, 13, 14, 15, 16, 18, 20, 22, 24]), (0x4000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 16, 19, 20, 21, 22, 23]), (0x4000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 20, 21, 22, 24, 29]), (0x4000, [12, 13, 14, 17, 19, 21, 28, 29, 30]), (0x100000000, [12, 13, 15, 16, 17, 18, 22, 24, 28, 29]), (0x4000000000000000000000000, [12, 13, 15, 16, 20, 21, 24, 29]), (0x4000000000000000000000000000000000000000, [12, 13, 15, 16, 20, 22, 24, 26, 27]), (0x4000000000000, [12, 14, 16, 19, 21, 23, 25, 29])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs76 :
    Inputs 5443200000 840 163 1080000 3183481 3 0 need76 base76 gridL76 gridH76 panels76 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows76 : panels76.ok gridL76.out gridH76.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected76 : Needed14_76 :=
  bands doneL76 doneH76 inputs76 rows76
    (xs := needed14_76) (by decide +kernel)

end SunCheck14
end

-- LocalK14R077
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need77 : Fin 14 → ℕ := ![243243, 11, 11, 124416, 5, 1, 81, 7, 1, 1215, 1, 5632, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base77 : Fin 14 → ℕ := ![243243, 8448, 4224, 124416, 34560, 2, 20736, 7, 1, 1215, 1, 16896, 2673, 54912]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels77 : Panels := ⟨1, 384, 770119, [], addDigits 0x3fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffc 14600 0x0, [(0x5d6756ebab16d8a7d6cde6fe28500000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2009, 2010]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2010, 2012, 2014]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2008, 2015, 2017]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2007, 2013, 2014, 2015]), (0x20002100004002000900000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2008, 2009, 2010, 2012, 2013]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2008, 2010, 2014, 2015, 2018]), (0x80000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2006, 2010, 2012, 2013, 2014, 2019]), (0x400000010400000000010000000000000000000000000000000000000000000000000000000000000000000000000000, [2005, 2007, 2008, 2009, 2010, 2017]), (0x38090800414a925402000000055a5d7edf7defb74db79f7d7fde3d375f6b2ddf597fff5decdf6d7f774ceddf4f6dd279, [2006, 2007, 2008, 2009, 2010, 2011]), (0x800000000010000000000000000000, [2006, 2007, 2008, 2009, 2015, 2016]), (0x2000000000000000000000000000000000000000000002000002000000000000000000000000000000100010800000, [2006, 2007, 2008, 2010, 2011, 2012, 2014]), (0x22000000000000000002000, [2006, 2007, 2008, 2014, 2015, 2016]), (0x100000000000000000000000000000000000000000000, [2006, 2007, 2009, 2010, 2011, 2013, 2014]), (0x2000000020000000000000000000000000002000002002000000000002000802000000000080, [2006, 2007, 2009, 2010, 2011, 2019]), (0x100000000000000000000000000000000000000000000000000000000000000000000000, [2006, 2007, 2010, 2011, 2012, 2014, 2019]), (0x800000000000000000000000000000000000000000000000, [2006, 2007, 2011, 2013, 2014, 2015, 2016]), (0x2082010002000002004000000080400080020000000082010000000000002000100000, [2006, 2008, 2009, 2010, 2011, 2012, 2013]), (0x80000000000000, [2006, 2008, 2009, 2013, 2015, 2016, 2018]), (0x800000000080000000000000000000000000000000000000000020000000000000, [2006, 2008, 2010, 2011, 2012, 2013, 2014]), (0x2000000000000000000000000000000000000000000000000000000000000000, [2006, 2010, 2011, 2012, 2013, 2014]), (0x80000000000000002000000000000000000000000000000000000080000000, [2006, 2010, 2011, 2012, 2013, 2014, 2019]), (0x100000000000000000000004000000000000000000004000000000000000000000000000000000004, [2007, 2008, 2009, 2010, 2011, 2012]), (0x80000000000000020110000000000000000820080000000040088010d00020000000100080008011020020020d02, [2007, 2008, 2009, 2010, 2011, 2017]), (0x100000000000000000000000000000000000000000000000000000000000, [2007, 2008, 2009, 2011, 2012, 2015, 2016]), (0x400080000000000000000084000020000000800000000000000000, [2007, 2009, 2010, 2011, 2012, 2013, 2014]), (0x10000000000000000000000000000000000000000000000000000000, [2008, 2009, 2010, 2011, 2012, 2013, 2017]), (0x2000000000000000000000000000000000000000000000000000, [2008, 2009, 2012, 2013, 2015, 2016, 2017, 2018]), (0x800000000000000000000000000000000000000000, [2008, 2010, 2011, 2012, 2013, 2014, 2017])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs77 :
    Inputs 5443200000 840 21 1080000 1398603 5 1 need77 base77 gridL77 gridH77 panels77 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows77 : panels77.ok gridL77.out gridH77.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected77 : Needed14_77 :=
  bands doneL77 doneH77 inputs77 rows77
    (xs := needed14_77) (by decide +kernel)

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
theorem item62_0 : Run 14 5443200000 (5443200000/6) 408565484 417719024 :=
  selected62 (needed14_62[0]) (List.getElem_mem _)
theorem item63_0 : Run 14 5443200000 (5443200000/6) 176806903 185257903 :=
  selected63 (needed14_63[0]) (List.getElem_mem _)
theorem item64_0 : Run 14 5443200000 (5443200000/6) 98104512 104118528 :=
  selected64 (needed14_64[0]) (List.getElem_mem _)
theorem item65_0 : Run 14 5443200000 (5443200000/6) 442270077 445568829 :=
  selected65 (needed14_65[0]) (List.getElem_mem _)
theorem item66_0 : Run 14 5443200000 (5443200000/6) 284001262 291420862 :=
  selected66 (needed14_66[0]) (List.getElem_mem _)
theorem item67_0 : Run 14 5443200000 (5443200000/6) 153564430 160457854 :=
  selected67 (needed14_67[0]) (List.getElem_mem _)
theorem item68_0 : Run 14 5443200000 (5443200000/6) 24202108 29697580 :=
  selected68 (needed14_68[0]) (List.getElem_mem _)
theorem item68_1 : Run 14 5443200000 (5443200000/6) 29698012 30008620 :=
  selected68 (needed14_68[1]) (List.getElem_mem _)
theorem item68_2 : Run 14 5443200000 (5443200000/6) 30015964 30181420 :=
  selected68 (needed14_68[2]) (List.getElem_mem _)
theorem item68_3 : Run 14 5443200000 (5443200000/6) 30363292 30482092 :=
  selected68 (needed14_68[3]) (List.getElem_mem _)
theorem item68_4 : Run 14 5443200000 (5443200000/6) 30181852 30247084 :=
  selected68 (needed14_68[4]) (List.getElem_mem _)
theorem item68_5 : Run 14 5443200000 (5443200000/6) 30283804 30334348 :=
  selected68 (needed14_68[5]) (List.getElem_mem _)
theorem item68_6 : Run 14 5443200000 (5443200000/6) 30247516 30274300 :=
  selected68 (needed14_68[6]) (List.getElem_mem _)
theorem item69_0 : Run 14 5443200000 (5443200000/6) 309360102 315209814 :=
  selected69 (needed14_69[0]) (List.getElem_mem _)
theorem item72_0 : Run 14 5443200000 (5443200000/6) 228039221 234349013 :=
  selected72 (needed14_72[0]) (List.getElem_mem _)
theorem item72_1 : Run 14 5443200000 (5443200000/6) 227976581 228038357 :=
  selected72 (needed14_72[1]) (List.getElem_mem _)
theorem item72_2 : Run 14 5443200000 (5443200000/6) 227768789 227786933 :=
  selected72 (needed14_72[2]) (List.getElem_mem _)
theorem item74_0 : Run 14 5443200000 (5443200000/6) 362791269 368942085 :=
  selected74 (needed14_74[0]) (List.getElem_mem _)
theorem item76_0 : Run 14 5443200000 (5443200000/6) 179436457 185662873 :=
  selected76 (needed14_76[0]) (List.getElem_mem _)
theorem item77_0 : Run 14 5443200000 (5443200000/6) 29685771 29700747 :=
  selected77 (needed14_77[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact ⟨⟨⟨⟨orient (d := 6) item62_0 (by decide),orient (d := 6) item63_0 (by decide)⟩,⟨orient (d := 6) item64_0 (by decide),⟨orient (d := 6) item65_0 (by decide),orient (d := 6) item66_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item67_0 (by decide),orient (d := 6) item68_0 (by decide)⟩,⟨orient (d := 6) item68_1 (by decide),⟨orient (d := 6) item68_2 (by decide),orient (d := 6) item68_3 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item68_4 (by decide),orient (d := 6) item68_5 (by decide)⟩,⟨orient (d := 6) item68_6 (by decide),⟨orient (d := 6) item69_0 (by decide),orient (d := 6) item72_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item72_1 (by decide),orient (d := 6) item72_2 (by decide)⟩,⟨orient (d := 6) item74_0 (by decide),⟨orient (d := 6) item76_0 (by decide),orient (d := 6) item77_0 (by decide)⟩⟩⟩⟩⟩
