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

def pack (clip pitch : Nat) : List Site → Nat
  | [] => 1
  | u :: us =>
    let tail := pack clip pitch us
    clip &&& roll (pitch+u.1) tail 0 u.2

def collect (pitch t j bits : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let part := (bits >>> (pitch*(t-x))) &&& ((1 <<< pitch) - 1)
    (part <<< (x*j)) ||| collect pitch t j bits xs

structure Grid where
  width : Nat
  t : Nat
  pivot : Site
  rest : List Site
  out : Nat

def Grid.sites (g : Grid) : List Site := g.pivot :: g.rest

def Grid.pitch (g : Grid) := g.width * g.t + 1

def Grid.ok (g : Grid) : Bool :=
  let clip := (1 <<< (g.pitch*(g.t+1))) - 1
  let bits := pack clip g.pitch g.rest
  g.sites.all (fun u => decide (u.1 ≤ g.width)) &&
  g.pivot.2.all (fun x => decide (x ≤ g.t)) &&
  g.out &&& collect g.pitch g.t g.pivot.1 bits g.pivot.2 == g.out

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

theorem packed {clip pitch w code : ℕ} {l : List Site}
    (hw : ∀ u ∈ l, u.1 ≤ w)
    (h : (pack clip pitch l).testBit code = true) :
    ∃ a b : ℕ, code = pitch*a + b ∧ b ≤ w*a ∧ Choice l a b := by
  induction l generalizing code with
  | nil =>
    simp only [pack, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,0, by simp [h], Nat.zero_le _, Choice.nil⟩
  | cons u us ih =>
    simp only [pack, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨x,hx,c,e,hc⟩ := rolling h.2
    obtain ⟨t,y,ec,lim,proof⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem u hv)) hc
    have l := Nat.mul_le_mul_right x (hw u (List.mem_cons_self ..))
    refine ⟨x+t, u.1*x+y, ?_, ?_, Choice.cons hx proof⟩
    · rw [Nat.zero_mul, Nat.add_zero, ec, Nat.mul_comm x, Nat.add_mul] at e
      rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]; omega

theorem collected {p t j y bits : ℕ} {xs : List ℕ}
    (h : (collect p t j bits xs).testBit y = true) :
    ∃ x ∈ xs, ∃ z < p, y = j*x + z ∧ bits.testBit (p*(t-x)+z) = true := by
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
    fun u hu => ok.1.1 u (List.mem_cons_of_mem _ hu)
  obtain ⟨a,b,eq,lim,c⟩ := packed hw hb
  obtain ⟨rfl,rfl⟩ := slice (Nat.sub_le g.t x) lim hz eq
  rw [e]
  have step := Choice.cons (u:=g.pivot) hx c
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

theorem Good.induce {k T m x u y : ℕ} (h : Good k T m x)
    (d : m ∣ u) (e : y ≡ x [MOD m]) : Good k T u y :=
  fun z hz => h z ((hz.of_dvd d).trans e)

theorem run_of_span {k T P R S lo hi : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (s : Span d S lo hi) :
    Run k T (S*P) (S*R+lo) (S*R+hi) := by
  intro x l h z eq
  apply span_hit (Z := x-S*R) c s (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show S*R ≤ x by omega)]

theorem Run.trim {k T m a b c d : ℕ} (p : Run k T m a b)
    (l : a ≤ c) (h : d ≤ b) : Run k T m c d :=
  fun x lo hi => p x (l.trans lo) (hi.trans_le h)

theorem Run.join {k T m a b c d : ℕ} (p : Run k T m a b)
    (q : Run k T m c d) (l : c ≤ b) : Run k T m a d := by
  intro x lo hi
  by_cases e : x < b
  · exact p x lo e
  · exact q x (by omega) hi

theorem Run.translate {k T m a b c d u : ℕ} (p : Run k T m a b)
    (div : m ∣ u) (start : c ≡ a [MOD m]) (width : a+d ≤ b+c) :
    Run k T u c d := by
  intro x lo hi
  apply (p (a+(x-c)) (by omega) (by omega)).induce div
  have s := start.add_right (x-c)
  rwa [Nat.add_sub_of_le lo] at s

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

theorem Run.reverse {k T m a b c d : ℕ} (p : Run k T m a b)
    (pos : 0 < T) (dv : m ∣ T) (start : m ∣ b-1+c)
    (width : a+d ≤ b+c) : Run k T m c d := by
  intro y lo hi
  let x := b-1-(y-c)
  have xx : x+y = b-1+c := by dsimp [x]; omega
  apply (p x (by omega) (by omega)).reflect pos dv
  rwa [xx]

/-- A gap list may be redundant, unsorted or overlapping. -/
abbrev Ranges := List (ℕ × ℕ)
def Inside (x : ℕ) (g : Ranges) : Prop := ∃ j ∈ g, j.1 ≤ x ∧ x < j.2

def Screen (k T m : ℕ) (g : Ranges) : Prop :=
  ∀ z, z < T → Hit k T z ∨ Inside (z % m) g

theorem Screen.start (k T m : ℕ) (pos : 0 < m) : Screen k T m [(0,m)] :=
  fun z _ => Or.inr ⟨(0,m),by simp,Nat.zero_le _,Nat.mod_lt z pos⟩

theorem Screen.finish {k T m : ℕ} (p : Screen k T m []) (pos : 0 < T) : Cover k := by
  refine ⟨T,pos,fun z hz => (p z hz).resolve_right ?_⟩
  rintro ⟨i,h,_⟩
  exact List.not_mem_nil h

theorem Screen.lift {k T m n : ℕ} {g h : Ranges} (p : Screen k T m g)
    (d : m ∣ n) (pos : 0 < n)
    (copy : ∀ x, x < n → Inside (x % m) g → Inside x h) : Screen k T n h := by
  intro z hz
  apply (p z hz).imp_right
  intro a
  apply copy _ (Nat.mod_lt z pos)
  rwa [Nat.mod_mod_of_dvd _ d]

def cut (a b : ℕ) (g : Ranges) : Ranges :=
  g.flatMap fun j =>
    (if j.1 < min j.2 a then [(j.1,min j.2 a)] else []) ++
    (if max j.1 b < j.2 then [(max j.1 b,j.2)] else [])

theorem Screen.subtract {k T m a b : ℕ} {g : Ranges} (p : Screen k T m g)
    (r : Run k T m a b) : Screen k T m (cut a b g) := by
  intro z hz
  rcases p z hz with yes | ⟨j,hj,l,u⟩
  · exact Or.inl yes
  by_cases lo : a ≤ z % m
  · by_cases hi : z % m < b
    · exact Or.inl (r _ lo hi z (Nat.mod_modEq z m).symm)
    · right
      refine ⟨(max j.1 b,j.2),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
        (Or.inr ?_)⟩,max_le l (by omega),u⟩
      simp [show max j.1 b < j.2 by omega]
  · right
    refine ⟨(j.1,min j.2 a),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
      (Or.inl ?_)⟩,l,lt_min u (by omega)⟩
    simp [show j.1 < min j.2 a by omega]
end SunRows
end

-- SunSweep
section
namespace SunRows

def copies (m f : ℕ) (g : Ranges) : Ranges :=
  (List.range f).flatMap fun i => g.map (fun j => (j.1 + m*i,j.2 + m*i))

theorem Screen.replicate {k T m f : ℕ} {g : Ranges} (s : Screen k T m g)
    (hm : 0 < m) (hf : 0 < f) : Screen k T (m*f) (copies m f g) := by
  refine s.lift (dvd_mul_right m f) (Nat.mul_pos hm hf) ?_
  intro x h inside
  rcases inside with ⟨j,hj,l,u⟩
  have lim : x / m < f := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  refine ⟨(j.1+m*(x/m),j.2+m*(x/m)),List.mem_flatMap.mpr
    ⟨x/m,List.mem_range.mpr lim,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_,?_⟩ <;>
    dsimp only <;> have := Nat.mod_add_div x m <;> omega

def sweep (g : Ranges) : Ranges → Ranges
  | [] => g
  | j::js => sweep (cut j.1 j.2 g) js

theorem Screen.sweep {k T m : ℕ} {g rays : Ranges} (s : Screen k T m g)
    (h : ∀ j ∈ rays, Run k T m j.1 j.2) :
    Screen k T m (SunRows.sweep g rays) := by
  induction rays generalizing g with
  | nil => exact s
  | cons j js ih =>
    exact ih (s.subtract (h j (List.mem_cons_self ..)))
      (fun l hl => h l (List.mem_cons_of_mem j hl))

structure Stage where
  factor : ℕ
  rays : Ranges

def ValidStage (k T m : ℕ) (s : Stage) : Prop :=
  0 < s.factor ∧ ∀ j ∈ s.rays, Run k T (m*s.factor) j.1 j.2

def Sound (k T m : ℕ) : List Stage → Prop
  | [] => True
  | s::ss => ValidStage k T m s ∧ Sound k T (m*s.factor) ss

def gaps (m : ℕ) (g : Ranges) : List Stage → Ranges
  | [] => g
  | s::ss => gaps (m*s.factor) (sweep (copies m s.factor g) s.rays) ss

theorem Screen.complete {k T m : ℕ} {g : Ranges} {stages : List Stage}
    (s : Screen k T m g) (hp : 0 < m) (ht : 0 < T)
    (h : Sound k T m stages) (done : gaps m g stages = []) : Cover k := by
  induction stages generalizing m g with
  | nil =>
    simp only [gaps] at done
    subst g
    exact s.finish ht
  | cons a as ih =>
    simp only [Sound] at h
    exact ih ((s.replicate hp h.1.1).sweep h.1.2) (Nat.mul_pos hp h.1.1) h.2 done

theorem certified {k T : ℕ} {stages : List Stage}
    (ht : 0 < T) (h : Sound k T 1 stages)
    (done : gaps 1 [(0,1)] stages = []) : Cover k :=
  (Screen.start k T 1 (by decide)).complete (by decide) ht h done

theorem certified_from {k T m : ℕ} {stages : List Stage}
    (ht : 0 < T) (hm : 0 < m) (h : Sound k T m stages)
    (done : gaps m [(0,m)] stages = []) : Cover k :=
  (Screen.start k T m hm).complete hm ht h done

end SunRows
end

-- SunBands14
section
namespace SunBands

def Band (k T P R S : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ b ∈ xs, SunRows.Run k T (S*P) (S*R+b.1) (S*R+b.2)


















































































































































































































def needed14_77 : List (ℕ × ℕ) := [(7005771,7020747), (7325259,7337547)]

def Needed14_77 : Prop := Band 14 5443200000 840 21 1080000 needed14_77

def needed14_78 : List (ℕ × ℕ) := [(6430119,11974839)]

def Needed14_78 : Prop := Band 14 5443200000 840 181 1080000 needed14_78

def needed14_79 : List (ℕ × ℕ) := [(6340371,10294899)]

def Needed14_79 : Prop := Band 14 5443200000 840 301 1080000 needed14_79

def needed14_80 : List (ℕ × ℕ) := [(1759065,7157220)]

def Needed14_80 : Prop := Band 14 5443200000 840 142 1080000 needed14_80

def needed14_81 : List (ℕ × ℕ) := [(6106592,11837792)]

def Needed14_81 : Prop := Band 14 5443200000 840 61 1080000 needed14_81

def needed14_82 : List (ℕ × ℕ) := [(5382356,10920812)]

def Needed14_82 : Prop := Band 14 5443200000 840 37 1080000 needed14_82

def needed14_83 : List (ℕ × ℕ) := [(2561532,7731708)]

def Needed14_83 : Prop := Band 14 5443200000 840 190 1080000 needed14_83

def needed14_84 : List (ℕ × ℕ) := [(1963891,7566796)]

def Needed14_84 : Prop := Band 14 5443200000 840 214 1080000 needed14_84

def needed14_85 : List (ℕ × ℕ) := [(2060550,2122290), (2192850,2238525), (2300580,2339640)]

def Needed14_85 : Prop := Band 14 5443200000 840 209 1080000 needed14_85

def needed14_86 : List (ℕ × ℕ) := [(5519173,10913233)]

def Needed14_86 : Prop := Band 14 5443200000 840 277 1080000 needed14_86

def needed14_93 : List (ℕ × ℕ) := [(5827168,8091253)]

def Needed14_93 : Prop := Band 14 5443200000 840 235 1080000 needed14_93

def needed14_97 : List (ℕ × ℕ) := [(6159962,8304977)]

def Needed14_97 : Prop := Band 14 5443200000 840 232 1080000 needed14_97

def needed14_102 : List (ℕ × ℕ) := [(4399821,18966051)]

def Needed14_102 : Prop := Band 14 5443200000 840 121 1620000 needed14_102

def needed14_103 : List (ℕ × ℕ) := [(4399566,18964851)]

def Needed14_103 : Prop := Band 14 5443200000 840 226 1620000 needed14_103

def needed14_104 : List (ℕ × ℕ) := [(4048023,18375735)]

def Needed14_104 : Prop := Band 14 5443200000 840 25 1620000 needed14_104

def needed14_105 : List (ℕ × ℕ) := [(3862592,18478880)]

def Needed14_105 : Prop := Band 14 5443200000 840 241 1620000 needed14_105

def needed14_106 : List (ℕ × ℕ) := [(3830625,18456417)]

def Needed14_106 : Prop := Band 14 5443200000 840 346 1620000 needed14_106

def needed14_107 : List (ℕ × ℕ) := [(3181328,17606888)]

def Needed14_107 : Prop := Band 14 5443200000 840 217 1620000 needed14_107


















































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

-- Raster14R077
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL77 : Grid := ⟨5, 1114, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 359, 383, 399, 404, 431, 447, 485, 503, 511, 575, 599, 629, 639, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1049, 1079]), [(2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749, 833, 889, 938, 1001, 1043]), (0, [0, 2, 3, 4, 5, 6, 7, 8, 12, 14, 18, 22, 23, 26, 30, 33, 34, 38, 40, 43, 54, 62, 68, 73, 98, 106, 110, 126, 138, 142, 173, 178, 187, 198, 208, 222, 223, 268, 278, 313, 318, 348, 358, 376, 398, 418, 430, 446, 448, 478, 510, 523, 538, 558, 574, 598, 628, 638, 670, 673, 698, 718, 754, 766, 798, 838, 862, 894, 898, 943, 958, 1006, 1022, 1048, 1078]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 188, 191, 199, 215, 223, 224, 239, 255, 279, 287, 314, 319, 335, 349, 383, 399, 431, 447, 449, 511, 524, 539, 575, 599, 639, 767, 863, 899, 959])], addDigits 0x4000300040000100000000000000004000004000004004000000000004001004000100000100000000000000000000000100000000000000000000004 4996 0x100000000000000800101020800000000060220000000000000001060104000000081110021a00040000000200100010022040040041a0400000000000000000000000000000000000020000000400100000000000000000100000004402000010000000000400100000100000000000000010000000000000020000000400100000000000000000100000004402000010000000000400100400000000000010000010030000100410000010080010500420500000000010800004004400100004020012100400104000420000800400120000010410502410400012480c10100430180010004010800014402000100014000410020000004400420000800430120000030410502410420812480c10400410580010804010800014402000100004020412120000870531000829524aa040442202af5ffffffffffffffffbffffffffffffffffffffefffffffbbfdffffeffffffffffbffefffffeffffffffffffffffffffffffffffffdfffffffbffefffffffffffffffffefffffffbbfdffffeffffffffffbffeffbffefffffffffefffffeffcffffeffbefffffefffffffaffbffafffffffffffffffffffbbfffffffbfdffedeffbffeffffffffffffffffffffbfffcfffbfffbeffffffff7ffefeffbdffffbfffffbef3ffffbffffffaffeffbfffefffffefffbfffbdffff7ffbffedffeffefbefafdbefbfffedbff3fffffbefe7ffefffbfffffffefbfdfffffffebfffbeffdfffff7ffefffdf7fffffdfff9fddfffffffffffffdf6f9f6fbeffffff7eeeffd65ffeb7ffffbfdffefefeffddfbffbffbe5f38facefff7d6adb55fbfbbddfd50a000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL77 : gridL77.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH77 : Grid := ⟨12, 1478, (0, [0, 22, 33, 44, 55, 66, 77, 88, 198, 209, 242, 253]), [(5, [0, 81, 216]), (3, [0, 15, 30, 180, 330]), (12, [0, 143, 286, 429, 715, 858, 1001]), (1, [0, 11, 22, 33, 44, 88, 121, 264]), (10, [0, 88, 176, 352, 616, 880, 1056, 1144])], addDigits 0x208490921040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001042484909202 12584 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH77 : gridH77.ok = true := by decide +kernel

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

-- Raster14R078
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL78 : Grid := ⟨13, 930, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 269, 279, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 479, 485, 511, 539, 566, 629, 639, 647, 674, 755]), [(0, [0, 143, 286, 429, 572, 715, 858]), (13, [0, 143, 286, 429, 572, 715, 858]), (1, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 55, 59, 62, 63, 69, 71, 79, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 159, 174, 179, 209, 223, 255, 279, 319, 349, 447]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 69, 74, 79, 80, 83, 89, 99, 104, 107, 125, 134, 139, 143, 149, 159, 161, 174, 179, 188, 199, 209, 215, 224, 269, 287, 314, 383, 404, 419, 449, 524])], subDigits 0x20000000000200000400000004004000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000008000400800000020000000000084800861a04a6494c0400c9a6dbffc8e00a0040000100100010400000c040218000000001400000000000041000000000000000004000100100000020020000800000044000104da5bffffeffefffefbfffff3fbfde7ffffffffebffffffffffffbefffffffffffffffffbfffeffefffffffffdffff7ffffffbffffefba5afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8440 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000008000400800000020000000000084800861a24a6494c0402c9a6dfffc8e00e0040000100000000400000c000210000000000400000000000000000000000000000000000000100000020021000000000044000104da6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL78 : gridL78.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH78 : Grid := ⟨10, 1347, (10, [0, 11, 22, 33, 44, 66, 88, 99, 165, 187, 220, 253, 264, 319, 341, 385, 429, 451, 484, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309]), [(1, [0, 64, 128, 192, 256, 448, 640]), (0, [0, 33, 99, 132, 198, 495, 891, 1023, 1122, 1287]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 175, 205, 235]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 111]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315])], subDigits 0x30001218009804004484002440000221800010c000802000000000020000010000000200000484000001204854400000c40201d6092c21148317004ab505405960104d437d229836b058895dfd6da861bb56fdd1695e7eddaf6cde9ffb376bdfdef5aeff1cf773cd6b7a16dff8fb7afe57e6777afffffdff5fdfff93eff7fff6bffdff7fd7fdfd77dfd775fd7ffff7b7ffff5fdff7fddf7fffffffffffffffff7ffffffffffffffff7fffffffffffffffff7ffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff8 11592 0x40000000000000000000000000000000004000020cc611005280c18901989120e8664464d26832411011b85b89d915304c0baca711ce530ce3fdd2fcfff9ff7ffcfffe000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH78 : gridH78.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R078
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need78 : Fin 14 → ℕ := ![143, 77, 891, 512, 5, 27, 1, 1, 189, 5, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base78 : Fin 14 → ℕ := ![143, 77, 14256, 13824, 2160, 432, 1, 1, 3024, 2160, 1, 456192, 4752, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels78 : Panels := ⟨1, 432, 1163808, [], subDigits 0x8 15676 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xbffffeffefffefbfffff3fbfde7ffffffffebffffffff7fffbef7ffffffdffffffffbff7a7fe79e5db59b4a3fb7d36592000370fb05a, [2695, 2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2712, 2713, 2715]), (0x1000100000000040008000000001000000000000041000000000000000004000100000000000000000800000000000000000, [2695, 2697, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2711, 2712, 2714, 2716]), (0x8000000800000020000000000084800861a2486494c0402c9a6dbbfc8e00200, [2695, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2712, 2713, 2715]), (0x400000c0002100000000004000000000000000000000000000000000000001000000000200000000000000001041a5, [2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2713, 2714, 2716]), (0x1000000000000000000000, [2696, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2712, 2713, 2715]), (0x20000000000000044000000c00, [2697, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2713, 2714, 2716]), (0x400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2712, 2713, 2714, 2716])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs78 :
    Inputs 5443200000 840 181 1080000 5201511 0 2 need78 base78 gridL78 gridH78 panels78 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows78 : panels78.ok gridL78.out gridH78.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected78 : Needed14_78 :=
  bands doneL78 doneH78 inputs78 rows78
    (xs := needed14_78) (by decide +kernel)

end SunCheck14
end

-- Raster14R079
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL79 : Grid := ⟨12, 985, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 125, 127, 134, 143, 149, 159, 161, 167, 174, 179, 199, 223, 224, 239, 242, 251, 255, 279, 299, 314, 319, 335, 349, 359, 377, 399, 559]), [(12, [0, 143, 286, 429, 572, 715, 858]), (0, [0, 44, 187, 374, 539, 649, 682, 759, 781, 814, 869, 880, 979]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 253, 264, 286, 297, 341]), (6, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 441, 560, 665]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 39, 41, 44, 47, 53, 55, 62, 69, 79, 80, 83, 104, 107, 119, 179])], subDigits 0x2222222000002202291238bf3e2cefffefe8000000000000000000000000000000000000000000000000000000000000000444444400000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdddddddfffffddfdd6edc740c1d310001010000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbbbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000008 3764 0x400000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbbbc0000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL79 : gridL79.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH79 : Grid := ⟨7, 1362, (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799, 1119]), [(1, [0, 64, 128, 192, 256, 448, 640, 768]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 75, 85, 100, 115, 135, 155, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715, 835, 955, 1115, 1255]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699, 799])], subDigits 0x4860140840011046001040615005004875148651407150c691793756cde5196d5099d5482100004168d552020004010406220341108300400104001508c7100705400414004241591607156141150424c94214974450c125054509cd9207a57dc73315775c5a35175755cc57b41459fc7377d77cc53197771cff57f7477dff5137d57ddf7ff7577dd77567dffe55977f55fcd41ffd515df7bfd7d7c58d355555fd7d761f45f5c755ff571dc6f75fdf5d74181d25d5c194ff752dd035c5375fff31dd5535dd317f571dd27575c73dc616ffd73ddd77fff77ddf33fe5747fd77ffe7dffff777f7fffff75f777ffff77fdff7dff7ffddfdffffffff7ff5fdffdffbfdff7fff7df7ef75fffdfdffdfffdffdffff7dfff5fff7dffdffffffffdfff7757ff7ffdddfffd7d5ff77ffdd7ff575fdd7ddd77f7f7ffff75ffd77fdf7f7f7dfdfdff3fd7dfffff5ff5dffdfd55fffdfff7f7fff7fdffffddfffd7777dffd7dffddff7ffff7ffdffffdf7fffdffdffffddf7f7dff7fffdfffff7fdffff7dfffdfffffff7f7fffdffffffffffdffdffffff5fffffffff7ffffffffffff7fffffdfffffff77ffffffffffddfffff7ffffffdfffffd7ff7fffffffffffdfffdffffffff7fffffffffffffff7dffffffffdffffffffffffffdfffffffffdfffffffffdffffffff7f7fffffffffffffdffffdfff7fffffffffffffffffffffffffffffff7dffffffffffffffffff7ffffffff8 4988 0x800000000000021080000000000008000100000000041808000400088000180428000000c0208060006010463008a221460791a711507319cf6dc275bcdf7ffbfed7fbf969fdfeb8000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH79 : gridH79.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R079
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need79 : Fin 14 → ℕ := ![1001, 11, 891, 512, 5, 27, 1, 7, 27, 5, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base79 : Fin 14 → ℕ := ![1001, 11, 14256, 13824, 2160, 432, 1, 7, 432, 2160, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels79 : Panels := ⟨1, 432, 1177753, [], subDigits 0x4 11968 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x88888880000000000000000000000000000000000000, [2726, 2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2741, 2742, 2744, 2745, 2746, 2748, 2749, 2750, 2751, 2752]), (0xffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffff7777777ffbbbbbbbfffffbbfbaddb8e8183a62000202, [2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2738, 2741, 2742, 2744, 2745, 2746, 2748, 2749, 2750, 2751]), (0x44444440000044045224717e7c59dfffdfd, [2728, 2729, 2730, 2731, 2732, 2733, 2734, 2737, 2738, 2741, 2742, 2745, 2746, 2748, 2749, 2750, 2751, 2753]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000, [2729, 2730, 2731, 2732, 2733, 2734, 2735, 2737, 2738, 2741, 2742, 2743, 2744, 2745, 2746, 2748, 2749, 2750, 2751])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs79 :
    Inputs 5443200000 840 301 1080000 5123859 1 2 need79 base79 gridL79 gridH79 panels79 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows79 : panels79.ok gridL79.out gridH79.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected79 : Needed14_79 :=
  bands doneL79 doneH79 inputs79 rows79
    (xs := needed14_79) (by decide +kernel)

end SunCheck14
end

-- Raster14R080
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL80 : Grid := ⟨6, 1057, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 251, 255, 279, 299, 314, 319, 323, 335, 349, 383, 399, 404, 419, 447, 449, 479, 524, 539, 559, 566, 599, 639, 647, 671, 674, 699, 767, 799, 809, 839, 863, 899, 1007]), [(6, [0, 1024]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 59, 62, 63, 69, 74, 79, 80, 83, 99, 111, 127, 134, 149, 159, 161, 174, 188, 209, 223, 255, 279, 314, 319, 323, 335, 383, 404, 447, 524, 566, 671, 767]), (0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 15, 17, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 79, 80, 83, 89, 95, 107, 134, 143, 159, 167, 179, 188, 191, 209, 215, 223, 251, 255, 269, 279, 314, 319, 359, 383, 404, 431, 447, 479, 485, 511, 539, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 59, 62, 63, 69, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 139, 143, 159, 167, 179, 188, 209, 215, 223, 239, 255, 269, 279, 287, 314, 319, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023])], addDigits 0x8000000010000004aff 6148 0x257fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff84afffffffffffffffffffffffffffffffffffffffffffffffff7ff7ffffffffffffffffffffffff6a0000040000000000000000008000008000000000000000000040040000000000000000400001ff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffb500ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffeffffffffffffffffeffffffb500ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff095ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedc0000080000000000000000010000010000000000000000000080080000000000000000800003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbfffffffffffffffffffffffffffffffffffffffdfffffffffffffbffffffffffffffffff7fffff7fffffffffffffffffffbffbffffffffffffffffbfffffffffffff7ffffffffffffffffffffffffffffffffffffffffffff7ff7fffffffffffffffffffffc010000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL80 : gridL80.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH80 : Grid := ⟨12, 1677, (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177, 1309, 1397, 1474, 1573]), [(8, [0, 15, 45, 105, 225, 465, 945]), (11, [0, 99, 297, 396, 693, 891, 1485]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287, 1573]), (5, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (3, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 130, 155, 175, 235, 265, 315, 355, 475, 535, 635, 715, 955, 1075, 1275]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 286, 319, 341, 385, 429, 484, 517, 583, 649, 693, 781, 869, 979, 1045, 1177, 1309, 1397, 1474])], addDigits 0x13100080981088a00b22020204a8c80aa22120042884909228021026220a3ab0aa32226a42daab1d2200a8b32860888b29830b85ce6d2b1180943a9032466c66c11081ea6a04c2d3f2086911262225c468183f31a2a184b6ba282a9a0c33a02afeba983132c889921bace5c8b2da5a4e9fc959f2c86c8089a0b57e6aab794f0ec827d7aee6c7dcab3a3b26726e8596d230be5f318aedd7da9bba9e862ed3a9a1362b66d279b1d69ea5989165d04f66334d88ae1863120fa68e8833b71a4c625aaea7198a931b649e0a3999392f33382e9ae8e6aebdbd33b87d9c19b3f61e8e976b338a8f619adbe3deeb219a0365fecc223633eca6493be62dad469bebb66dea8eada52e28ffcf3ba1f6ca421a59383eb83ea26ad0d689a5b743ecfe7ebf929e64e6da75e25f7cd2e9b7def92cbedb659e59617fd425aedb7b97273fce0cf6f253ef8acae98ee8dd966825e05ffc87ef6deaeefd9b64ded76da7ae3b75bbdb2b936ae0effbeef0093ce73f3e978979933bb5fe5dbcbed526fa5b6fdb197fbffb3bb7d9fd9bd96f7edf6d7ffdf696f3c99b99e7ae4d33dffff79ae1ba97ff779bffa99fcbf79edbfd7e6b35dfffe7d7febd9edd76f6ffbc3efbe7dfffbf935faff7d9b3bf7faeaffb7cf4dbedf9fba9b6fd7ffbeb759eff97b7ebe5ced9fff7ffbff7f72efbeff7f3db7fffefffdebf3ff6efffefe9fffffffff7bfb4dfffbbaeffefffffbf9fcbedfbd973f7fff7dbffffff5bfffbff7bf3bddfbfffeefbffffdffffffb5f7fffcff7fdfbffffffffbefbfff7ebffbf6e7ffeffff7bf7fffeff2fffddfcff7fbfff7affdfff65fefdaebefb6fbfff7ff7ffe5ffbfffffffffffdffffb5ff7dffdfbb76fefff7ffffcfffff7ffffb7ffffdfffffbfeff7f7ddffbbfffff6ff7ddf7ff7ffffeffffffeffffbff77ffffffbd7dffffdfffdfff77ffff7ffffffffffff7ffffffbfff7fff7fffffffdfbffffffffffcfffdfdfffff7fffffdbbffefffefffbfffefdefdf7fffbfef7ffffff6fffdffd7ffeebffddfbffffffedffffbfffffffdecfeffeffffffffefffffffd7fbfffffffffffffdfffff7ffffbffffffffffbffff7fffffffffffff7ffffff7ffffffffffbdfffffdffffeff6fffffaffffffffffff7ffffefff7feffbfffffefffff7ffffffffe7fffffffffffedf7fffbffffffffb3ffff7efffffffdffffdfffffffffffffbedffffffffffffffff7fffffffffdfffffbfffeffffffffffffffffffff7fdfdffffffbefffffffffffffff7fffffffffffffffff5ffffffffffffdfffffffddfffffffffffff7fffff7ffffffffffffffffffff7fbfbfffffffffffffffffffffffff7fffffffffffffeeffffffffffefffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffdfffd7ef7fdfffffffffffffffffffff7ffffffffffffffffffffeffbffbeffffffffff7ffedffeffffffffffffffffffffffffffffeffbcfffffffffbfffffffefffff7ff7fffffff7fbffdffff7ffff7fffdfefffef7ffbff7fff7ffffffffffeffeefbfbfffffffffffdffffeffffffffefffffefffffffffffffefffdff7ffffffffffffffffffff7f3fff7fffdfff7ffeeffff7fffffbffedffffffffef7ffffffefefffffffff5fffbffffdffcffff7ffffffffffffffffffdfffffffffff7ffffffffffffffffeeffdfbfffffffbffbfffefffffffff7fffbffffffffffffffdfffffffffffff7fffd7fff7ffff7ffbffffffffffdfefffffff7dfffff7f7efffffdfffdf7fffffeff6ffedffbfffffffffffffffffffddfffffff5dffffdbffdfdfffffffffffffffffffffffff7ffff9fffbfffffe7fffffddffdffdbffeffffdfdfffffffffffffeffeffffffffffffeffcfffffffffffff7fdeddffffffffffffffffffffffffffbfffffdffffefffffeffffffffffefdfffffffffffdffdeffffffdffffffdfffffbfdfffffffffffffbfdfffffffefffdffff6fffffffffffffeefbfdfffffdfdffdfffdf7ffdffdfffffffff97fffff7fbffffffffffffefffffffbfffffbfffefdfffffdffffffffff7ffffffffffefffffffbf6ff7fffffffffbfdffdbffffdfffdfdffff7dffdff7ffffffde7fffbffffdfffff7fbffbfdffffffefdfffffb7ffeff7dfffffffffffff77dfddfddffff7fefffffefffffffdafbffffffdffffdffffffffffffffdffffffff7eebf5dfffefffffffffff7fffdfffdffffffffffeb7ffffffdffff7ff7ffefdffff6fffd7eff7defffffffffffbfffcbbffffffdffff77fbfdffffeffff7cfffbfefffffffbff76ffddffbffffffe4fffffffffffdfffbf4fffdf5ffff27ff7fffbffdf7bfdfbff7ededfffffefffbbffeeffffeffbbfffffefeff97fefffffbfdfffffffdfbffbffaefbff7fbbffffbfdfbfbf6fffffdff7dfdffdfff977f7ffbfdffff7fffffffbefffdef9efbafffff7dfbfdfeffdff7fffff5bf6ffbbbffffffdffffbfdbeffefffffffffdfff77ff7ff9b3ffe7ffffbffbfbf7beffffffef7dfff9f7fffbffbffbbffbff7d9ffb3ffefffff7dfafbfcfedfbff6dfe4df6fffbbddbfbeffefeefdfdd7fffcbfddff9edf7fdecb79bfff3cd3dffff7ff7fffefe8df7ead8cfb3ffeedddfbffbdf7dff7dfff7ff679fd7fcfe7ffdfbf9fffffb3ff7eff5efc9bffeff7cdefbffee5f7fbe7dfddffffedaf37dfe7bf9ff79efffedbfbeefefeefbaebfddfc96c9ffff5f759fdf3ff6edfd9effddfafb6fbe7bafda49feffff7c8e5dfefbc9f4d6cd67de5367faeb2cfeffb4d2cfeef2dab99b3b2f9cedecbf517cdfef66bbad7cf8cfe5bfff6cd069fcb2cea69e54acdeeeee9ae9ae9a89f7f7b377cc89ddba493494c937d458ac9f69e6e6492b923b2a966acdfa6924a285a6b6c265bbca1632566475492d94006292416a86482c9af93c0ac84d78692592c0a4538075901180f8496496690e84665490c92282442cb2a280d2408845482410688c420074 1124 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH80 : gridH80.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R080
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need80 : Fin 14 → ℕ := ![143, 11, 456192, 25, 1, 189, 1, 1, 675, 1, 512, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base80 : Fin 14 → ℕ := ![45045, 3465, 456192, 1575, 1, 945, 1, 1, 4725, 1, 512, 31185, 3465, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels80 : Panels := ⟨1, 315, 4228, [], subDigits 0x8 18276 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x20000000000000000000000000000000000000000000000000000000000000000000000000000, [13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 32]), (0x7b50000000000000000000000000000000000000000000000000000000000000000000000000000, [14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27]), (0xfffdffffffffffffffffffbfffffbffffffffffffffffff7df7dfffffffeffffffffdfffff, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29]), (0x800800000000000000000000000, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29]), (0x100000000000000, [14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 28, 29, 33]), (0x48ff00000000000000000000000000000000000000000000000000000000000000000000000000, [14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 28, 29, 32]), (0x4000004000000000000000000000000000000000000000000000, [14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]), (0x200000, [14, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 33]), (0x20000000000000000000000000000000000000000000020020000000000000000000000, [16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs80 :
    Inputs 5443200000 840 142 1080000 1399335 4 0 need80 base80 gridL80 gridH80 panels80 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows80 : panels80.ok gridL80.out gridH80.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected80 : Needed14_80 :=
  bands doneL80 doneH80 inputs80 rows80
    (xs := needed14_80) (by decide +kernel)

end SunCheck14
end

-- Raster14R081
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL81 : Grid := ⟨11, 1226, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 62, 63, 71, 74, 79, 83, 89, 95, 99, 107, 111, 119, 127, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 224, 239, 251, 255, 269, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 419, 431, 447, 479, 485, 503, 511, 524, 559, 566, 575, 639, 647, 671, 674, 719, 755, 767, 799, 809, 863, 895, 944, 959, 971, 1049, 1079, 1119, 1133]), [(0, [0, 11, 22, 33, 44, 154, 187, 253, 297, 374, 385, 517, 583, 605, 649, 693, 759, 781, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 19, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 62, 74, 95]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 29, 31, 34, 41, 44, 59, 62, 63, 71, 74, 79, 80, 89, 104, 134, 174, 224, 239]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 682, 693, 759, 781, 814, 869, 880, 979, 1045, 1089, 1144, 1177, 1221])], subDigits 0x137fff000000000000000010703f1fffe6ffffafbffbfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec8000ffffffffffffffffef8fc0e000190000504004000100000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc026fffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffe00ffffffffffffffffef8fc0e00019000050400400010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000003fd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000002002db5fffffffffffffffffffffffffffffffffffffffffffffffffffec81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec81ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd90002 3544 0x26fffe0000000000000000002002db5fffffffffffffffffffffffffffffffffffffffffffffffffd90002000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL81 : gridL81.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH81 : Grid := ⟨13, 1570, (4, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 26, 27, 35, 41, 47, 53, 55, 62, 71, 80, 83, 107, 111, 125, 143, 161, 167, 188, 215, 242, 251, 323, 335, 377, 431, 485, 503, 566, 647, 755, 971, 1007]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (5, [0, 27, 81, 108, 162, 189, 243, 351, 405, 513, 729, 918, 1053]), (8, [0, 27, 81, 108, 162, 189, 243, 351, 405, 513, 729, 918, 1053]), (3, [0, 16, 32, 48, 64, 112, 160, 208, 272, 352, 496, 640, 832, 1072]), (9, [0, 7, 14, 21, 35, 49, 56, 77, 105, 119, 161, 182, 245, 329, 371, 497, 560, 749, 1001, 1127])], addDigits 0x58001a2200001808c040044380008008002442008619a680c1a01008101a0b08134c4088410158490088786010412086a84290c2b4d01810120196034167c26908018822e90924010d3e02112c10b40052101692061602c212c46e0cc959050201404d933dd36125c218a59043d0262000904084a010219085c0b80c1195501831b6422658120c4a109519da00c209335340544a1c621036543149a0ec419434cca0dc250510438ed21bc2fac0067a0819895bac0e736a066b7459e860c4f5ec1c04f0a6137112537845308336d1436ae96dbc5a7d509e5a26990d360e7d9618ee76e24c309cef7acf502bd462205f4d9fda4fea73fb55f5e195d9ddf6fb7fdcde7d87919f4f79eb27fbc915e9e13bbb699d5f0d6b9aa5f2df5b5eda7fdf9bdb726f33ede92df9ef7128f9755df76da9a3e7c0567fbe96e96fd6d7dff6dbff5c53dc9de1fbbf7ae746af6ffa67fe7d7dbcd7fff79aff6fd64d7b5e17f4a25e7256bc1fd7cb36bbabcf7ef9e5ef3b618f5ef7f3ff5d1c53777eedcadbdbec564fdfff697d9ff9fec7b9f5fbc5e6bad8f9db7bfddfdd53ff710ff7ef7dc5df7d77dd6e8b7dbd9edfff97b9fe16db6f2a7f7fc8fe5a76fa6d7f5f6dffdbcfffdbcfc7dfe1afdfdfb7d73dcedf5fff57dffff9ebfffafd666bedb3ff6dffdffffafffcb6bb7fffdfeffb9feffefe3fefef7f7efff972fd7fe7ff6ffbeff1fd7f7ebe7bff7fdffffff3ff7edde7ffffbfbfffeff7dfbffbfffdf57c7fffefeff7dffd7fffffffffffffefbe7f9bfd7f7fff7dffd7ffff5dffefbff7defffeff5ffffffbef6ff6fefd5fdfdbdfe7fffdefd7757fefdffeffe7fdfdffdfff7ffbe39f7fefddfbfbfb7defe9ffffff3ff7ff3fddf7befffcfedf7fbf7ffffffbffebfffef9feffeff9ffefefffbdfd7fb7ffdffffff7bfebdf7feffffffd9fdfceffdfffffedfffffbfffffdfffffc75fffffffef7fddffffffeffffff7f7fffdfedddfdff7ffdffffffffffffdfd77fffffffff77fdffffdffffdffefffffff7ffffdfffffffffeffffffd7ff7feffffffffffffffffdfffffffffffdfffff7ff7fffffafffffffffffffffefffffffffffffffffdfffffffffffeffffffffffffffff7ffffdfffffffffffff7ffffeffdffbfbfffbfdfffffdfffeeffdfbffffffffbfbffbffffff7cf7effdfbffff7f7fffff3fffffefffffffffbfffdfffdfffffffffffffffffff7fffdfffdffffffffdffffffbffffffffffffffefffffffffffffffffbfffdfffffffffdffffff7fffffbffffffeffffffffdefffbffffffffffffefeffffffdfbffffffffbffffffffffffffefffffffffffffffffffffffffffdfffffdffffffbfffffffffffffffffffefffffffffffffffffffffffffffffffbfffffffeffffff7f7fffffffffffffdfffffffffffffffffffffffffffffdf7fffffffffffffffffffbffffffffffffefffffffffff7fffff7fffffffffffddffff7ffffffff7fffffffffffffe7fffbfffffefefffffeffffffdffdffffffffffffffffffffffdfffffffffffffffbfffbffffffffbffffff7ffffffffffffffffffdfffffbfffffffffffbffffffffffffffffffffff7ffffffdfffffffefffff7ffffffffffffdfffffdfffffffffffff7fffffffffffffbfffffffffffffff7fffffff7ffffffffffbffffffffffeffffffffffffff7dfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffefffffffffffffffffffffffffffffffffbeffffffffffffffffffff7fffffffffffffffbfffff7fefffffefffffffffffffbfffeffffffffeffffffffffffffdffff7fffffffdfffffdfffffffffbffffffffff7fffffffffffffffffffffffffff7ffffffffffff7fffffffffffbfffffffffffffbfffffffffffffffff7ffffffffffffffffffbfffffffff7ffffffbfdfffdffffffffffffffbfffffbffffeffffffffffffffffffffeffffffffffffffffefffffffefffffffffff7ffffeeffffdffeff7ffffffff7bffffffffffffffffffffffffffff7ffffffffffbfffffdffffff6fffffdfffffffffffffffffffffffffffffffff7defffffffffffffbffffeffffffffffffffff7ffffeffdfffffdffffffffffff57fefdffefdfffdfdffdfff7ffbffbeffeffffffffbfffffbfffffffff7fffffdf7fefffeffffffdf7fffffffffff7ffeffffffffffffefeffffffdffb7ffbfffffffffe7ffffffffffffffdf6fffffeffffffffffbff7ffffdbf7e77fffff7fbfbf9fffffdfeffffff7f7fff5fedfdfffffffd7ffffffdf7dfdff7fffffffffffffdffffdffdffffefffff6dffffddeeffbffdfe7fffffffef7f6dfffffffeff7fffffffbfffffeffdedb7ffdf7fdff7b7dfffa5dbfffadfedffff7fffdf7ffdff7ff6ffcfffffebbdfaffbffffffdf7fff7df7ffeffffb7df7fecfbffde9b7dffdbfdffff6dffbeafbdfb6f97bffdbebf79ffcffd7cf3cdfdfbffffff6ff7fb7f7fffeff6f77ffb9eefd7ff5fb7db6be7ffefff7f7d4fff4fbfdfedf79ffdf5df7dbeaef4f6f37bff5efbfcfbedfcf9fdfd32f96ddb6db5ff7dbefb7f3fee6f2f974d86bf7d3edf4c771bfd5e9adf3f9fe7adffebbd9a2ba7cf7d27f7fdf5bafbf0daefaefb7fbffaef3ed369e7bfadf5bf7de48bfdf09dcdf4ffbf86bfff36996fe5bf6d7fdfdde5fb6fbdf37f96fdefbc925db2aff9b6d4f1f7f03b37d34bf497e967ff6b65fb2d21fc4fe0dfdfb553af54b7fd37df3e37de6befdb5d7d767b07990d0bdb41271b297c1befe59b5555d7bf64b2e5a5b2c5ed3b59fdae0c219b2d35756fa5f62727a35734be4e8c9b735c9a5de0d2592c3c2dbdbf4f2c016da0a7c9b4bec0e7b68be6b74196924e6f564b041f0b2487013737004700396d102826965904a6c14de4e2689041a0a2c92182e124208002c6c12cf002bc4601047059a084d8a736850e12094c94492cb35d0d8758241020349e10679881108a03b0920914f0c02182412dd081258769a0b0a12493240692ca84d210029044d21248021a58040258212a0224202d244c0405802d80d81130920a00028093026980c24b04104b208380040001208100002001000b0020180100003021200404302400800100101000801 1056 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH81 : gridH81.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R081
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need81 : Fin 14 → ℕ := ![143, 11, 6237, 512, 5, 27, 1, 1, 27, 35, 1, 456192, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base81 : Fin 14 → ℕ := ![45760, 11, 6237, 2560, 320, 8640, 1, 1, 8640, 2240, 1, 456192, 11, 45760]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels81 : Panels := ⟨1, 320, 1226, [], subDigits 0x8 18968 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x9bb200000000000000000000000000000000000000000000000000000000000000000000000000, [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 25, 27, 31, 33, 34, 35, 36, 37, 39, 40, 43, 44]), (0x4df8000000000000000000000000000000000000000000000000000000000000000000000000, [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 25, 27, 31, 33, 34, 35, 36, 37, 39, 40, 44, 45]), (0xff64000003ffffffffffffffff3e3402800000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 31, 33, 35, 36, 39, 41, 42, 43, 44]), (0x7fc000000000000000041c090000000000000000000000000000000000000000000000000, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 31, 33, 35, 36, 39, 41, 42, 44, 45]), (0x800b01000064000141001000040000000000000000000000000000, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 31, 33, 35, 36, 39, 41, 42, 43, 44]), (0x6c7fff9bfffebeffeffffbffffffffffffffffffffffffffff, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 31, 33, 35, 36, 39, 41, 42, 44, 45])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs81 :
    Inputs 5443200000 840 61 1080000 5767072 1 0 need81 base81 gridL81 gridH81 panels81 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows81 : panels81.ok gridL81.out gridH81.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected81 : Needed14_81 :=
  bands doneL81 doneH81 inputs81 rows81
    (xs := needed14_81) (by decide +kernel)

end SunCheck14
end

-- Raster14R082
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL82 : Grid := ⟨6, 1117, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 209, 215, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 349, 377, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049]), [(2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 27, 31, 34, 35, 39, 41, 49, 53, 55, 63, 69, 74, 79, 80, 83, 95, 99, 111, 127, 149, 167, 174, 223, 255, 269, 279, 287, 299, 319, 349, 399, 447, 479, 539, 559, 629, 639, 699, 799]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 71, 74, 79, 80, 83, 95, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 174, 179, 188, 209, 215, 223, 224, 255, 269, 279, 287, 314, 335, 349, 377, 383, 399, 404, 447, 524, 566, 671, 674, 755, 767, 944]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 314, 319, 323, 335, 377, 383, 404, 431, 447, 485, 503, 511, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079])], subDigits 0x2fffafafbefbbfbfdffffeffffffffeffefffffffbffffffffbeffefffdffefffffffefbfffffffffffffffffffffff00014141001101008000000000000000040000000000000001040040008004000000000000000000000000000000003ffffffffffbffffdfffbffbffbefffffeffffbfffbfffeffffef9ffbfdbffffffffbfffbfffffffffffffffffed800bffffffffbfffffbffffffffffffffbfffffffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffc0000000000400012000000000000000000000000000000000000400002400000000400000000000000000000000000fffffffffffffffbffffffffffffffffffffffffffffffffffffefffffeffffffffeffffffffffffffffbfffffffffd0000000010000000010010000000010010000000400000000010400000400000000410400000000000010000000400ffffffffffffffffffbffffffffffffffbfffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffc00000000000000000104004004100000100004000400010000102004000000000000000400000000000000000123ffffffffffffffffffffbffffffffffffffc 2956 0x10000000010400012010000000000010000000000400000000000400002400000000410000000000000000000000000bffffffffbeffffb7fbffbffffffffbfffffffffefffffffffffffffff7ffffffffffbefffffffffffffffffffffffc0000000000400002010000000000000010000000000000000000000002000000000000000000000000000000000000ffffffffffeffffb7fbeffeffefbfffffbfffefffeffffbfffffe7feff6ffffffffefffeffffffffffffffffffb60000000000000400002010000000000000010000000000000000000000002000000000000000000000000000000000000bffffffffbeffffb7fbfffffffffffbffbffffffefffffffffffefffff6ffffffffefbefffffffffffffbffffffeffc000000000000000000000000000000000000040004000100000060040040000000040040000000000000000001280000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL82 : gridL82.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH82 : Grid := ⟨12, 1379, (9, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 359, 383, 479, 511, 575, 639, 719, 767, 959, 1151, 1279]), [(8, [0, 25, 75, 175, 375, 775]), (0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (2, [0, 33, 99, 132, 231, 297, 495, 627, 792]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 511]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 429, 539, 693, 814, 869]), (12, [0, 11, 22, 33, 44, 55, 77, 88, 99, 154, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089])], subDigits 0x10c1308019338f170ba885a8a9802a90558507282d1600c116cc1900cd76f98440bcc88a57c1310612b0578789880e9390d4943cccca5f0e90616cd24109d2cc48d07876b5ce1878c8f5fc19e5ffde9cc0dffd1d1ddab93704ff7ddfcdff0eb7e5ffdf1aedff7cbdf4fdbe9ffe3effd7dddf7db7d2af25dbfb37fa7bcffbff3fffdf3fb6db7ffd5f78fffcfffefbfe7fefffffb7efdffdfffffdf3f7df7ffffb6fbffaffdefff73fffbb7bafff9ffeefefe6dff7fffffefffcffdfb7ffedebffeffdfdfffcdffdfefffffaffddbef9ffbefffeffffff6d7effeeff7ffdfeffcfbdef7f7ffffffffffffffffffffcfefdffecfdeefdfffffdfffddfffbffffff9dfdbfffdfffdfffffdffffffffb7ffbdbfffffbbffbfffffffeff9bdfbff7ffb7fbfbb7f7ffffffdfbffbfdffffffb8ffffffdfffffbfffffffffffffffbfffffffbfffff7ffffffffffffffffffffffffffffeffffffffffbbffbf77fffffdffffffffffffffeffffffbbfbfffffdfffbfffffffffffffdffffffffefffffffffffffffffffffffffffffbf7ffffeffffffffbfe7fffffffffffffffffffbffffffffffffffbffffeffff7fffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 9896 0x8000000000000100000010001002000000000004000200000000000004000000020000020042000100000002c0000a00000901002004003002000141200100a004808010010040650180a11040c0154200c008001008104040144860602b217438740048501d20606b66b2b03550d83c5e60646b6e383c35fb7e5cffe8fe00000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH82 : gridH82.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R082
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need82 : Fin 14 → ℕ := ![143, 11, 891, 12800, 1, 189, 1, 1, 675, 1, 1, 456192, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base82 : Fin 14 → ℕ := ![54054, 4158, 12474, 12800, 1, 378, 1, 1, 9450, 378, 1, 456192, 4158, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels82 : Panels := ⟨1, 378, 4468, [], subDigits 0x1 14968 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 14, 15, 16, 17, 19, 21, 24, 26, 28]), (0x10000000010000000000000000000010000000000400000000000000000000000000010000000000000000000000000, [12, 13, 14, 16, 17, 19, 21, 22, 23, 26]), (0x10000000000, [12, 13, 14, 16, 18, 19, 21, 22, 25, 26, 28]), (0x400002000000000000000000000000000000000000000002000000000000000000000000000000000000, [12, 13, 15, 17, 19, 21, 23, 24, 25, 27]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000, [12, 13, 15, 17, 20, 22, 23, 25, 26, 28]), (0x10000000000000000000000000000000000000000000000000000000000000, [12, 13, 15, 18, 20, 22, 23, 25, 27]), (0x400400410000000000000000000000000000000000000000000040000000000000000000000, [12, 14, 15, 16, 18, 19, 20, 21, 23, 25, 28]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000, [12, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26]), (0x10000000000000000000000000000000000000000000, [12, 14, 16, 18, 19, 20, 22, 23, 25, 27]), (0x5050400040400000000000000000000000000000000000400010000001000000000000000000000000000000000, [12, 14, 16, 18, 19, 21, 23, 25, 26, 27]), (0x2fffafafbefbbfbedfefbefbffbeffeffeffffbffbbfffefffbef9efbfdbfeffffffbefbbfffffffffffefffffed800, [12, 14, 16, 18, 19, 21, 23, 25, 26, 28]), (0x400, [13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 28]), (0x400000400000000400000000000000000000000000, [13, 14, 15, 16, 19, 21, 22, 24, 25, 28]), (0x400000000000000000000000, [13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26]), (0x4000400010000002004000000000000000000000000000000000123ff, [14, 15, 16, 18, 19, 20, 21, 23, 25, 28])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs82 :
    Inputs 5443200000 840 37 1080000 5262908 4 0 need82 base82 gridL82 gridH82 panels82 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows82 : panels82.ok gridL82.out gridH82.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected82 : Needed14_82 :=
  bands doneL82 doneH82 inputs82 rows82
    (xs := needed14_82) (by decide +kernel)

end SunCheck14
end

-- Raster14R083
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL83 : Grid := ⟨10, 1196, (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(10, [0, 1001]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 26, 27, 34, 39, 41, 44, 53, 62, 69, 80, 89, 104, 125, 134, 139, 161, 179, 188, 242, 314, 404, 447, 485, 559, 566, 629, 719, 755, 809, 944, 971, 1119]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 104, 107, 111, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 377, 383, 404, 419, 447, 485, 503, 511, 559, 566, 575, 629, 639, 647, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 215, 223, 224, 239, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 503, 524, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 1007, 1049, 1079, 1119, 1133, 1151])], addDigits 0x1000000000004000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffefeffbfffffffffffbff3fc303f1411011 10052 0xc03cfc0ebeefeeffffffffffbffffffff7fffefffffffeeffffbfffffffbfffafffff7fffffffffffbfffffffffffbffaffbeffffbfffffaffffbfefeefffffefffffebffffffefbffffffbffbffeffb7fffbafffffbfffffffffeff040005000001101040000040000001140000000001140140000100000004000001000000041000001004800040040000000000000140001000001000000000005000100001000000040040100005000104041100145141001000140140004105845140101104104144140100144140004104101045105005104041041104001141101040000041041041000008045101001100101040101041005105000049105104efbefeffbeffffffbfefafbfefbfbffbaefbebeeffebfffbfffefefbeffbfffffefbaffefbeeffffffff6ffffeffafffffffffefefbf041000000000101004001000000004000101000000000000000000004000000008040100000001101004000000040005001008000000000001000000000000000000000000000000000000000040000001000140000000000000000000001000000001000000000000000140ebbefaffbefaefefbbffffbbefbffefbfebfffeebaefffbfffeffefbffbefffff7ffeeffffafbaebefbaffafbafbfefaffeeb2ffbefb001004000001000040001000100040004100100000100000004041041105000000040005001001000004041001044000001001001000fbfffaffbffbefeffeffeffbefffbefbefffffffbbebffbeffefbafbffbfefaeffffeffbfbeefeffaffffffebeebeefbffaebbebfeff04000100100510104410004400400404410414000504004500110500400414514900110404010114414584410114010510514c044044fbeffbfffffaefefbfffefbffffffaffbefbeffffeefffbffffebefbeefbfbfff7fbeeffffefffeffebefbafbffbfefeefffb2ffbfbbebbebeffaefbefefbeeffffeffbfbbfbaeffebeebaebffbaffeefaffafbaebaeb6fbfefafbfefeebaebb7beefeefbefaefaeb6fbaebb14410110410410104410404410400504907ce81ffffbfebaffbebbfbeefbebaebeffeffaebeebfffaefb7beebeefaeffefafbbebeebf104105104101000000001004000004004141101144140100001100004045040009041104005005141144800045040105101049004144ebbefeeffefeefefbfefffbbfffffeeb7f8717e040101004000041040140000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL83 : gridL83.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH83 : Grid := ⟨11, 1313, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144]), [(4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 105, 133, 161, 168, 203, 273, 329, 343, 413, 518, 553, 693]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 63, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 319, 349, 399, 447, 559, 699]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221])], subDigits 0x130ac3cdcf312db2d5ce3ad8fbcb246bbd6e3fa6eef84e9fac7deeaeb5fedbfed35bffeb9def35cff6bedefad67bcd7b79adedbefffcffffcbcfbfeeffbff6bffffbdffbffef7f2fffbff6fffeff7bee73edfbfffebbdef7ffff6ffffffbfffffff7fbfffbffffffbfe7ffeffeffffffffffef7dffbfbfffffffffffffffeffffff7f7fffefffffffffffffffffeffffffffffffffffbffffffffffb7ffffffffffeffbffffffbffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9164 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000200000000000000000000800000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000200000000000000000000004044000000000000000000000000000000000000000000000000000000200040000000000000000000840008000008000800000000000000600040001004000048000004000000000000000040000000000000000000000000040001000000000400000000100000200100000800000000002000040001200100800014200100808000104000290020200080009000008140140800210068801000b0004000190002001c00026024008820020004b082148a48410844042c8430164159104520a800009390020029340159148f228c58510486042e830101964500128900020904998c348863021a40a5084c2052e10c9628e035cc824012250064e6b2c2b4c3c940012aa582103443da1b480d21a0a034d2d455687909a525b284d613394c2918b5b214fe4252dcbe693574983bba5e49c1b5b11501fb320b4f25197fa69634ae5a79e2ff2924f70e9cd2fbac19617d9a0498de7493cbcf4b6b2da306979e53876feda9b38db517dfa78e67ed9d5d7ef2fbeff95474ff9cebfaffcb5ffdef9aafffb25d57f9ddebffa0dfb5ff92fffffffffffffffffffce7ef3ffffffffffffffff7fef9ffffee7ffefbb7bfffffdffffffcfffffeffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH83 : gridH83.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R083
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need83 : Fin 14 → ℕ := ![3575, 11, 456192, 1, 1, 675, 7, 1, 27, 1, 12800, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base83 : Fin 14 → ℕ := ![3575, 4752, 456192, 1, 1, 10800, 3024, 1, 432, 1, 12800, 14256, 4752, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels83 : Panels := ⟨1, 432, 570804, [], subDigits 0x4 14776 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1325, 1333, 1337, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1326, 1327, 1331, 1332, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1323, 1328, 1333, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1324, 1328, 1332, 1335, 1344, 1345]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1325, 1332, 1333, 1334, 1346]), (0x4000100000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1326, 1327, 1328, 1329, 1336, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1322, 1328, 1331, 1333, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1324, 1325, 1327, 1331, 1332, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1324, 1326, 1329, 1333, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1327, 1329, 1333, 1344, 1345]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1327, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1328, 1333, 1334, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1329, 1336, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1325, 1336, 1344, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1323, 1332, 1333, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1329, 1330, 1332, 1334, 1337]), (0x40000000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1329, 1332, 1336, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1331, 1332, 1334, 1336, 1346]), (0x40000000000000000000000000000000000000000000000000000, [1321, 1324, 1328, 1336, 1337, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1327, 1329, 1331, 1332, 1344, 1346]), (0x40000000004000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1327, 1334, 1336, 1345, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1328, 1329, 1336, 1345, 1346]), (0xebaefaefaefaefefbbefafbbefbfbaeb2e8203e000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1329, 1332, 1336, 1345, 1346]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1329, 1333, 1334, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1325, 1332, 1334, 1336, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000000, [1321, 1326, 1328, 1330, 1333, 1337, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000, [1321, 1326, 1328, 1333, 1336, 1344, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1324, 1325, 1327, 1336, 1344, 1345]), (0x40000000000000000, [1322, 1323, 1324, 1326, 1331, 1332, 1336]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1324, 1326, 1333, 1344, 1346]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1326, 1330, 1336, 1344, 1346]), (0x4000000000000, [1322, 1323, 1325, 1326, 1331, 1332, 1333, 1334, 1346]), (0x4000000001000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1326, 1332, 1336, 1345, 1346]), (0x4004000000000004000000000000000000, [1322, 1323, 1325, 1327, 1332, 1337, 1345]), (0x104100000100000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000, [1322, 1323, 1325, 1327, 1336, 1344, 1345, 1346]), (0x8000100000000100000000000000001000008000000, [1322, 1323, 1326, 1327, 1331, 1332, 1336, 1345]), (0x40000000000000000000004004, [1322, 1323, 1326, 1327, 1332, 1336, 1337, 1345]), (0x1000000000000000000000000000000, [1322, 1323, 1326, 1328, 1332, 1336, 1346]), (0x40000000000000000000000000000000000000000, [1322, 1323, 1327, 1328, 1329, 1331, 1333, 1337, 1346]), (0x1000000, [1322, 1323, 1327, 1328, 1332, 1336, 1337, 1345]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1322, 1324, 1326, 1328, 1332, 1344, 1346]), (0x1000000000000000000000000000000000000000, [1322, 1324, 1326, 1333, 1336, 1337, 1346]), (0x40000000000000000000, [1322, 1324, 1332, 1333, 1334, 1337, 1345, 1346]), (0x1000000000000000000800000000000000000000000, [1322, 1325, 1326, 1327, 1334, 1335, 1345, 1346]), (0x4000000000000000000000000000000000000, [1322, 1325, 1326, 1328, 1329, 1336, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000000, [1322, 1325, 1326, 1329, 1335, 1336, 1345]), (0x1000000000000000000000000000, [1322, 1325, 1330, 1331, 1332, 1333, 1335, 1337]), (0x100000000000000000000000000000000000000000000000000000000, [1322, 1326, 1327, 1329, 1334, 1335, 1345, 1346]), (0x40000000000000000000100000000000000100000000000, [1322, 1326, 1327, 1329, 1336, 1345, 1346]), (0x4000000000000000000000000, [1322, 1326, 1327, 1331, 1334, 1335, 1346]), (0x4000000000000000000000000000000000000000000000000, [1322, 1326, 1328, 1329, 1335, 1336, 1346]), (0x40, [1322, 1326, 1329, 1330, 1335, 1336, 1346]), (0x1000000000000000000, [1322, 1326, 1330, 1333, 1337, 1346, 1347]), (0x1000000000, [1322, 1326, 1331, 1332, 1336, 1346]), (0x100000040000000, [1322, 1326, 1332, 1333, 1334, 1336, 1337, 1346]), (0x100, [1322, 1332, 1333, 1334, 1335, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1324, 1327, 1329, 1336, 1344, 1345]), (0x1004000000000000000000000, [1323, 1324, 1327, 1332, 1334, 1336, 1337]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1324, 1332, 1333, 1334, 1336, 1344, 1345]), (0x40000000000000000000000000000, [1323, 1325, 1326, 1327, 1336, 1337, 1345]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1325, 1326, 1336, 1344, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1325, 1327, 1329, 1336, 1344, 1345]), (0x8038e80ebaebeebaffaebafbeebaebaeb6fbeefaebaebaebaeba7baebaebaefaefaeb2ebaebb, [1323, 1325, 1327, 1329, 1336, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000, [1323, 1325, 1327, 1332, 1336, 1337, 1345]), (0x100000000, [1323, 1325, 1332, 1334, 1336, 1345, 1346]), (0x40000040000000000000000001000000000000000000000000000000000000000000000000000000000000000000, [1323, 1326, 1327, 1335, 1336, 1344, 1345]), (0x40000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1323, 1332, 1333, 1335, 1336, 1345, 1346]), (0x100000000000000000000000000000000000000000000000000000000000000, [1324, 1325, 1327, 1329, 1332, 1344, 1345]), (0x40000000000000000000000000000000, [1324, 1325, 1327, 1332, 1334, 1336, 1337, 1345]), (0x100000000000000000000000000000000000000000100000000000000000000000000000000000, [1324, 1325, 1329, 1332, 1336, 1345, 1346]), (0x1000000000100000, [1324, 1325, 1329, 1333, 1336, 1337, 1345, 1346]), (0x4000000, [1324, 1326, 1334, 1336, 1337, 1346, 1347]), (0x4000000000000000000000000000000000000000000000000000000000, [1324, 1327, 1328, 1336, 1337, 1345, 1346]), (0x1000000000000000000000000000000000, [1324, 1328, 1335, 1336, 1337, 1345, 1346]), (0x40100000000000000000000000000000000, [1325, 1326, 1329, 1336, 1337, 1345, 1346]), (0x1000000000000000000004000000000001000, [1325, 1327, 1328, 1329, 1333, 1337, 1345, 1346]), (0x40000000000000000000000000000000000000000000, [1325, 1327, 1329, 1332, 1336, 1345, 1346]), (0x1000004000000105100000000000000004000000100100000004000040000, [1325, 1329, 1332, 1336, 1345, 1346]), (0x40000000000000000000000, [1326, 1327, 1328, 1329, 1334, 1336, 1337, 1346]), (0x40000000000000000000000000000000000000000000000000000000000000, [1326, 1330, 1333, 1335, 1337, 1345, 1346]), (0x1000000000000000000000000000000000000000000000000000, [1327, 1329, 1333, 1334, 1336, 1337, 1345, 1346]), (0x1000000000000000000000, [1327, 1332, 1333, 1334, 1336, 1337, 1345, 1346])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs83 :
    Inputs 5443200000 840 190 1080000 1347612 3 1 need83 base83 gridL83 gridH83 panels83 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows83 : panels83.ok gridL83.out gridH83.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected83 : Needed14_83 :=
  bands doneL83 doneH83 inputs83 rows83
    (xs := needed14_83) (by decide +kernel)

end SunCheck14
end

-- Raster14R084
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL84 : Grid := ⟨8, 1325, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279]), [(8, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221, 1309]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 755, 809, 839, 895, 944, 959, 971, 1007, 1079, 1119, 1133, 1151, 1214, 1279, 1295]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295])], addDigits 0x10002002 10512 0x4004000000000000000100000000000010100120020000800000000000000000800010004000c0000002002000000002000000081400002000400000480000080002200000200000000000000000200000000000082000010000000000081bffffbbdff7fffffffff7bfbfffffdbffbffffff7d77f7fdbf5bffbff7ed3d1fdeb7ffdfffffff40001020000200000100108000000008000000000000000001100000800005045100000100000001a04a24a4ca2890806c9419cc34c920300841028a2586139c8cc841930221b44a3aa04a2586c869000040000008000000000200000000000300208001000000000000000000000000a00100000000028028900320a2000082586a30d225a4c021008a2096100e561948024c0887db20ea0120860b2084000002004120024000030100000000000000900000000800014000020004004002400410000000100000100022004000006000000800000100000004000010906900022000000000000000000800002030420114510000010c15080010c06110802510d94087090d800144048208800b0090102580139beffad4cd67fbdfe4daf98afbcfa5bbdfefb3df7c3f539994dd6fb237ff062d5017ed16baede53fffeffffffdffffffffefffffffffffffbfffffffbfffffbfebbffffffff7ffffd6ffbffffffffd02c08894064014804c20d3408041454a01053c020020100868814104144808024828020400004dffffbfffffb7ffffffffbdffffffffdffffffffffffffffedfafffffffffffefff7bfffffffffff4080502000104120002020040000224204100100820808080c000a44085353f0e14830f0000002bf7f7ff7fffffffffffffffffffbf7fffbffff7ffdbffdfffffffffefffdfffbff97ffffbb7fbef80000052402600080000410000040401080011002482031000490012620084900852001a810000a20080000000002000880c02a0000010000000000000004000143080004092160108401108000085bbe9f6dedd65dadfe4ff7b0df6cda7b7ddffb37d76d6eb1ed44fef927f65c3fdf5d7ff75db5de5c00090050010002001001080200000480000080000000000091080008000003201000040002000077fb5da7b35d76bff9b69e433cbb69fcf67bfd975925bec6351b7be48fdd67bb5c05fb5d279379602000004114400000000014080102002120004100100081100804000c000080001b40000100904197ff7edfef77fedff7fa7ffdf2dfafffffffbfff7db6fbbbfe5d7fba3ff582fdf13ffdf79eddf7d66df5dffbfdf77ffddbebf5fffffbffbf3df6dffffffbfeff2f6cbf7ef5959df3dbf9b4fffffde7fff5dfdf75d77f7fff79f57bfff79fcfe7bfdd77d37ffc73793dff7dfdfebbbdfa5fb7fff93ffe160800100800020001920009069000001008020041209003019108242004321142600860b2110420c02802120000100002080000010500c26100000030124020082900500904010036012020110001a69fb92598cff5ffc9a4925db79f7952bf5d71bedf7f97b358f65f7465db281a82abfaad3fdbc81800010084a00000020120010100141000000200003202091820a00112003e508be00008104482200080681114912000c80417984810400010004514450005091480030040541801410004410410c6000000400210000000200020000008000010000001000022200000000800015020080020040000808000804001000000000044800401480000010400301400490010001000111000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL84 : gridL84.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH84 : Grid := ⟨13, 1541, (3, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 26, 29, 31, 35, 39, 44, 47, 53, 59, 63, 71, 79, 89, 95, 107, 119, 127, 134, 143, 159, 179, 191, 215, 239, 255, 269, 287, 319, 359, 383, 431, 479, 511, 539, 575, 639, 719, 767, 863, 959, 1079, 1151]), [(0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (1, [0, 55, 110, 165, 275, 385, 440, 605, 825, 935, 1265, 1430]), (5, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (8, [0, 3, 9, 12, 21, 27, 45, 57, 93, 117, 189, 237, 381, 477, 765, 957]), (6, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955])], subDigits 0x480080cb28020808b00a60028829900340968209820a0ca2086d329229a4cb48a4824882bac22dac4ce79c91ad6ec18c22abce63c2a5a9432f24a3086a528dea134f329a6d28d21a1cc369649b842e9a5ce1eea528cfd7bda698faae9c6ba7da698cebc927bb7aa696693692653edac9a6936b9692ed2c9aebae9e69ec924ba1aa23fe0f7cf70eb6ebacfaca7e9acf367e6ba59267a8f6e32cb2aa4e720749ac421b2c241d20322860c10eb29dbb220a0870c628aa6aaca0486da0eaecb8eba85ce10cceb41072cc2af0cc2062d225be64a8e7e226faccae4ed53a7a433ddae9a8f279ecab4b06f28ffeb39b7df6c529ffcbfc60dd2dfac478badb79f6e3edf6ff2da6deef7e9f6b7f9f69f6d7f86fb5bbfdfb923daffa7bff77fbec7af6f5aa6fecbe6bafea5bbffaefe7fb6db79aefe3ba7fafbbfbd7f3efbfbddeaf99fbfff6fbbffdf7affeff4fb9fffdadff6f7ff3edafdacefffffb7cf26d72f6ddedb3df7df7cf7db7cb7db74e6db5fbfde5df4df59f69e6db59e6cf6df4de4cf79e7de4de7defcf60efbfc8e72dc487ae35e58c78e7d65bb77041e50e5de79d6dd5de698dfa5d7fdf5de7cadda19cff840f59c7de3d86dcda35faecb5dc7dc4df7b8ddbffa75b6d77fb5fb71acfbff7f925fad5efe6fb3ffedbe5bff9bfed9baffefadf3fdf6f3eceffbefffffefbcdefb3ef6ebbef3feeef3df6ff7fbffbe7b5ff6e7dcfffffef6ebff76fff97ef25ff6f7fff7f3fdfedfef3ff7fffefefb7fffdbe797fb79bf7b7ff7ff6fb6ffffffff7fffff7bfefb4feffeeffe9f4fed9ccfbef65ba6fb7367ba5b65bac934ba6d24ffdefccdffffef17d7edbefb3eb69f67beed7f92ef65d24d65d6df2ca79deec2ecf3eebddad7278d169e7e8ea56e7e3ebbe0a2682aa53a6b24864ba57e1aa65abf2efb5f271bce3e5e279d7d7a8f3a9ce07a52dd9fd6ad7f3f3cefdb67efdaef3adf7baef77d6ebbeefebaaeffbaafcccfff6e47fdfaee7e5e7aef5f9cf7feefffdfd7fedf77feeffefeffdef6bdff7ffeefff6f5fffeffffeffdffefffbfffefef7feffe77efbfe7bd7ffffdeeffefefdfff7ef6dffeffbf7ff7ffffffdefefefb7ffefffffffffffffffef7dffbefff7fffffffeffbff7fffefffef7feffffffefffffffffffff7feffffbfffffffffbfffff7dbfeffffeffefff977fffffcfffffffffffbfffdfffffffffbfffffbeffffffffdffffffff7dfffffffffffff7ffff77fff7fffffffffffffeff7ff7dffffffffffdfffffffffffffffff7fffffffffffffffbdffffffffffffffffffffff7ffffffffffbffffffeffff7fefffffffeffffffffffffffffffffefffffffffffffffffffffffffffff 10456 0x8000000000000000000000900000004000000000000000000000000000000000000000000000000000400000000000000000100001000000000000000010000000000000000000000000000000000000000000000000040000000000000000000001000000000008000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000220000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000000000000000000000000000000000000000000000020000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000001000400000000000000000000000000000000000400000000000000000004000000000000000000000000000000000000000000000010000000000000000000000000000000000400000000000000000000000000000000000000000000002080000000040000000002000000000000002000000000000000000000000000400000000000000000004000000000000000000000000000000200a0000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000400000000080000000000080000000000000002000080000000000000000000000000080000000080080000000000000000000000100000000000000000000000082000000000080000400000200000000000082000002000000080000000000000080001000000000080000000000400000000010200000000400000080080002000000000400000000080000000404400800000000004000800100000010100840100004004000804804020900000800000000104800000000000000400080080000000000080000000002000000080000080000000000000000080002000100400002010800100000480000104080080582100012000484006090000d800000200804144849101240001040801241a0124504001020104004904104b04104004104900904184104104104100184d80000884410da4084504094184104004414d04584104014904004120024100104104120124110024d84104100134d0002502092450410490413413102412490402412452082001016c02150004866000820d40036009102500029064004840984120900905921908360948a608601888790480402006482500484110004018582084590134096d02486500516092592486434080582c364825a2db64b67a25b6514084924c02b245a4904b24f22965b2890eb3cb3792ff3d964b6df3d96cf6df6fb7df7db6fffdf6df5fefbbdb7db6ef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH84 : gridH84.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R084
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need84 : Fin 14 → ℕ := ![143, 275, 456192, 7, 1, 27, 25, 1, 27, 1, 3584, 22275, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base84 : Fin 14 → ℕ := ![45045, 17325, 456192, 315, 1, 945, 1575, 1, 945, 1, 3584, 22275, 11, 45045]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels84 : Panels := ⟨1, 315, 5300, [], subDigits 0x8 18244 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x80000020000000000000000000000000000000000000000000000000, [17, 18, 19, 21, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x4000000000000000000000000000000000000, [17, 18, 21, 22, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x8000000000000000000000000000000, [17, 18, 22, 23, 25, 26, 27, 30, 33, 36, 40, 44, 49]), (0x10080000000000000000000000000000000002000000000000000002000000000000000000, [17, 19, 20, 21, 24, 25, 26, 28, 30, 33, 35, 37]), (0x200000000000000000000000000000000000000000, [17, 19, 20, 21, 26, 27, 33, 35, 36, 37, 41, 42, 46]), (0x800000000000000008000000000000000000000000000000000000000, [17, 19, 25, 26, 27, 30, 33, 35, 37, 39, 42, 44, 46]), (0x10000000000000000000000000000000000000000000000000000000, [17, 20, 21, 24, 25, 26, 28, 30, 31, 33, 34, 35, 37]), (0x200000000000000000000000000, [17, 20, 22, 27, 28, 30, 33, 35, 37, 42, 46, 48]), (0x1000000000000000000000000000000, [17, 20, 24, 25, 26, 28, 29, 30, 33, 37, 40, 42]), (0x1000000000000000000000000000000000000000000000000, [17, 20, 24, 25, 26, 28, 29, 33, 34, 36, 37, 42, 45]), (0x200000000000000000, [17, 20, 24, 25, 28, 33, 35, 37, 42, 44, 45, 46]), (0x20000000000000000000000000000000000, [17, 21, 24, 25, 26, 28, 30, 33, 35, 37, 44, 46]), (0x200000000000000000000000000000, [17, 21, 24, 25, 26, 29, 33, 34, 35, 36, 37, 45, 46]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000, [17, 22, 23, 24, 26, 27, 28, 35, 37, 39, 46, 48]), (0x8000000000000000000000000000000000, [17, 22, 23, 24, 26, 28, 30, 33, 35, 37, 46, 48]), (0x8000000000000000000000000000000000000000000000000000, [17, 23, 24, 25, 27, 28, 35, 37, 40, 42, 44, 46]), (0x8000000000000000000000000000000020000000000000000, [17, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 37, 42]), (0x20000000000000000000000000000000000000000000020000000000000000000000, [17, 25, 27, 32, 33, 35, 37, 39, 40, 42, 44, 46]), (0x800000000000000000000000000000, [18, 19, 20, 21, 25, 26, 33, 35, 37, 39, 42, 44, 46]), (0x2000000080000000000002, [18, 19, 20, 24, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x800000000000000000000000000000000000080000000000000000000000000000000, [18, 19, 20, 25, 26, 27, 33, 35, 37, 39, 42, 44, 46]), (0x40000000000000000, [18, 19, 20, 29, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x40000000000000000000000000000000000000000000000000000000000000000000, [18, 19, 24, 26, 28, 32, 33, 34, 36, 41, 43, 45, 46, 47]), (0x10000000080000000, [18, 20, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x100000, [18, 21, 23, 24, 25, 26, 28, 32, 35, 37, 39, 46, 48]), (0x800000000000000040000000000000000000000000000000000000000000, [18, 22, 23, 26, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x4000000000000000, [18, 22, 26, 29, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000, [18, 24, 25, 26, 30, 32, 35, 37, 38, 39, 40, 48]), (0x200000000000, [18, 25, 26, 27, 31, 32, 33, 34, 36, 44, 49]), (0x20000000000000000000000000000020000000000000000000000000000, [19, 20, 22, 29, 31, 33, 38, 39, 40, 41, 42, 45]), (0x820, [19, 20, 23, 24, 25, 27, 35, 37, 42, 44, 46]), (0x20000000000000000000000000000000000000000000000020000000000000, [19, 20, 24, 25, 29, 33, 35, 37, 42, 44, 45, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000, [19, 20, 25, 27, 29, 32, 33, 36, 37, 39, 40, 41, 44, 47, 48]), (0x800000000000000000000000000000000000000000000, [19, 21, 22, 26, 33, 35, 38, 39, 42, 43, 44, 46]), (0x8240000000000000000000000000000000020000000000000000000, [19, 21, 23, 24, 25, 33, 35, 37, 38, 42, 44, 46]), (0x20000008800000000000000800000000020820800204004000800000000000000000020000, [19, 21, 25, 26, 33, 35, 37, 38, 39, 42, 44, 46]), (0x8000000000000000000000000000000000000000000000000000000000800000000000, [19, 22, 26, 27, 33, 35, 37, 39, 41, 42, 44, 46]), (0x200000000, [19, 23, 24, 25, 26, 33, 34, 35, 36, 37, 44, 46]), (0x800000, [19, 23, 24, 25, 27, 35, 37, 38, 42, 44, 46]), (0x200000000000001000000000000000000000000, [19, 23, 24, 25, 32, 33, 34, 35, 36, 37, 44]), (0x4000000000100004000040000000000000000000000000080000000000000000000000000000, [19, 23, 24, 26, 31, 33, 35, 36, 37, 44, 46]), (0x1, [19, 23, 26, 30, 33, 35, 36, 37, 39, 42, 44, 46]), (0x80000000000000000, [19, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38]), (0x40000100000000000000000000000000000000000000000000000000000040, [19, 24, 26, 31, 33, 35, 36, 37, 44, 46, 47]), (0x8000000000000000000, [19, 24, 31, 32, 33, 34, 35, 36, 37, 38, 41, 50]), (0x4000000000000000000000000000000000000000000000000000000000000000020000000, [19, 24, 32, 33, 35, 37, 41, 42, 44, 45, 46]), (0x4000000000000000000000000000000000000000000000000000000, [19, 25, 26, 27, 29, 30, 33, 35, 37, 39, 42, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000, [19, 25, 26, 27, 33, 35, 36, 37, 38, 39, 41, 42, 46]), (0x800000000000000000000000000, [20, 21, 22, 23, 24, 25, 30, 31, 33, 35, 44, 46]), (0x40000, [20, 21, 22, 25, 29, 30, 33, 35, 37, 44, 46, 48]), (0x40000000000000000000000000000000000000000000000000, [20, 21, 22, 25, 32, 33, 35, 36, 37, 39, 42, 46]), (0x4000000000000, [20, 21, 22, 26, 27, 30, 31, 32, 34, 39, 41, 43]), (0x2000000000000000000000000000000000, [20, 21, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37]), (0x200000000000000000000000000000000000, [20, 21, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000, [20, 21, 24, 28, 31, 33, 34, 35, 36, 37, 40, 44, 47]), (0x400000000000000000, [20, 21, 27, 28, 32, 33, 34, 35, 37, 42, 46]), (0x1000000000000000000, [20, 22, 23, 30, 31, 33, 34, 35, 39, 42, 44, 47]), (0x100000000000000000000000000000000000008000000000000, [20, 22, 24, 25, 27, 35, 36, 37, 42, 44, 46, 47]), (0x100000000000000000000000, [20, 22, 24, 29, 33, 34, 35, 37, 42, 44, 45, 46]), (0x4000, [20, 22, 25, 26, 27, 30, 33, 35, 37, 39, 42, 44, 46]), (0x800000004000000000100000100000000000000001000010000000010000000012000001000000, [20, 23, 24, 25, 30, 33, 35, 37, 42, 44, 46]), (0x800800000000000000, [20, 23, 24, 25, 33, 35, 37, 42, 44, 45, 46]), (0x40000000000000000000000000000000000, [21, 22, 23, 24, 25, 33, 35, 37, 38, 42, 44, 46]), (0x8000000000000000000000001000000000000, [21, 22, 23, 25, 27, 30, 32, 34, 35, 39, 43]), (0x4000000000, [21, 22, 23, 26, 30, 33, 34, 35, 37, 39, 42, 44, 46]), (0x8000000, [21, 22, 24, 25, 26, 32, 35, 37, 38, 39, 46, 48]), (0x800000000000000000000000000200000000000000000000000000200000000000000000000, [21, 22, 25, 26, 33, 35, 37, 38, 39, 42, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000, [21, 22, 25, 29, 30, 33, 38, 42, 43, 44, 45, 46, 47]), (0x1000000000000000000000000000000000000000000000, [21, 22, 26, 27, 30, 33, 34, 35, 37, 38, 40, 43]), (0x200000000000000000000000, [21, 23, 24, 25, 26, 32, 35, 37, 39, 40, 46, 48]), (0x100000000000000000, [21, 23, 24, 25, 28, 33, 35, 37, 38, 42, 44, 46]), (0x100000000, [21, 23, 24, 26, 28, 30, 32, 33, 34, 35, 37, 46]), (0x8000000000000000000000000000, [21, 23, 25, 28, 32, 33, 36, 39, 40, 41, 44, 49]), (0x8000, [21, 23, 25, 33, 35, 37, 38, 39, 40, 42, 44, 46]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000, [21, 24, 25, 26, 28, 29, 35, 37, 38, 39, 46, 48]), (0x24d24024331966b7f934924234b36128566bac17590590c4201249648c890003400573412693790, [21, 24, 25, 26, 28, 30, 33, 35, 37, 38, 46]), (0x140000001000000000000000080000000000000000020100028000104000100008040000000, [21, 24, 26, 28, 30, 33, 34, 35, 37, 38, 46]), (0x8000000000000000000000000000000000000000000000000000000000000000, [21, 25, 28, 32, 33, 34, 35, 36, 37, 41, 44, 46, 48]), (0x100000000000000000000000000000000, [21, 25, 32, 33, 35, 37, 39, 40, 42, 44, 46, 47]), (0x8000000000000000000000000000000000000000000000, [22, 23, 24, 25, 26, 27, 32, 35, 37, 39, 46, 48]), (0x800000000000000000000000000000000000000000000000000000000000000000000000, [22, 23, 24, 25, 29, 33, 34, 35, 36, 37, 44, 46]), (0x40000000000000000000000000, [22, 23, 24, 26, 31, 33, 35, 36, 37, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000, [22, 23, 24, 28, 30, 33, 35, 37, 38, 42, 44, 46]), (0x40000000000000000004000000000000000000000000000000000000000000000000000, [22, 24, 25, 26, 32, 33, 35, 36, 37, 44, 46]), (0x40000000000000000000000, [22, 24, 25, 27, 32, 33, 35, 36, 37, 41, 46, 50]), (0x40000000000000000000000000000000000000000000000000000000000000000, [22, 24, 25, 29, 33, 34, 35, 36, 37, 38, 40, 41, 46]), (0x1000000000000000000000000000000000, [22, 24, 25, 32, 33, 35, 36, 37, 41, 44, 46]), (0x40000000000000000000, [22, 24, 26, 28, 31, 34, 35, 36, 37, 38, 39, 47]), (0x100000000000000000000000000000000000000000000000, [22, 25, 26, 27, 30, 32, 33, 35, 37, 39, 42, 44, 46]), (0x800000000, [22, 29, 30, 31, 33, 35, 39, 41, 42, 43, 44, 46]), (0x8000000000000000, [23, 24, 25, 26, 28, 30, 34, 37, 38, 41, 42, 45, 50]), (0x100000000000000000000000000000000000000000, [23, 24, 25, 26, 28, 32, 35, 36, 37, 39, 46, 48]), (0x8000000000000000000000000000000000000000000000000000000000000, [23, 24, 25, 26, 28, 33, 35, 36, 37, 44, 46]), (0x4000000, [23, 24, 25, 26, 30, 31, 33, 35, 36, 37, 44, 46]), (0x200000000000000, [23, 25, 26, 30, 33, 34, 35, 36, 37, 44, 45, 46, 48]), (0x40000000000000000000000000000, [23, 25, 27, 32, 33, 35, 37, 39, 40, 42, 44, 46]), (0x4000000000000000000000000000000000, [24, 25, 26, 27, 28, 35, 37, 38, 39, 46, 48]), (0x8088100400000000204000800004420104080000000000400100001400000040080000000004, [24, 25, 26, 28, 30, 33, 35, 36, 37, 38, 46]), (0x1000000000000000000000000000000000000000000000000000000000, [24, 25, 26, 29, 32, 33, 36, 37, 42, 43, 44, 45, 47]), (0x40000000000000000000000000000000000000, [24, 25, 26, 30, 32, 35, 37, 38, 39, 40, 46, 48]), (0x8, [24, 25, 26, 32, 33, 34, 35, 36, 37, 39, 44, 46]), (0x1000000000000000000000000000, [24, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 42]), (0x4020000000000000000008000000000080000000000000000000000000000000000000000000000, [24, 26, 28, 30, 33, 34, 35, 36, 37, 38, 46]), (0x40000000000000000000000000000000000000000, [24, 26, 30, 33, 34, 35, 36, 37, 38, 43, 46]), (0x1000000000000000000000000000000000000000000, [24, 28, 29, 32, 33, 35, 36, 37, 41, 43, 44, 46]), (0x200000000000000000000000000000000000000000000000000000000000000000000000, [25, 26, 27, 28, 29, 30, 32, 33, 35, 37, 44, 46, 48]), (0x40000000000000000000000000000000000000000000000000000000000, [25, 30, 31, 32, 33, 35, 37, 39, 40, 41, 42, 44, 46])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs84 :
    Inputs 5443200000 840 214 1080000 1818991 4 0 need84 base84 gridL84 gridH84 panels84 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows84 : panels84.ok gridL84.out gridH84.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected84 : Needed14_84 :=
  bands doneL84 doneH84 inputs84 rows84
    (xs := needed14_84) (by decide +kernel)

end SunCheck14
end

-- Raster14R085
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL85 : Grid := ⟨10, 1055, (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 79, 83, 89, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 191, 199, 209, 223, 224, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 671, 674, 699, 719, 809, 839, 863, 899]), [(3, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 31, 34]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 220, 253, 264, 286, 319, 341, 374, 429, 484, 539, 693, 869, 880, 913, 979]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 26, 29, 34, 39, 47, 53, 59, 63, 71, 79, 80, 83, 89, 107, 125, 127, 134, 143, 191, 447]), (10, [0, 11, 22, 33, 44, 55, 66, 77, 99, 143, 154, 165, 187, 209, 220, 253, 264, 286, 319, 341, 374, 385, 429, 451, 484, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979])], subDigits 0x1 9860 0x20022222200000abaaaaaaaaaaababaabc000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL85 : gridL85.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH85 : Grid := ⟨11, 505, (8, [0, 1, 2, 3, 4, 5, 7, 9, 14, 15, 19, 23, 29, 31, 39, 47, 63, 79, 119, 191, 239, 255]), [(0, [0, 143, 286]), (11, [0, 55, 110, 165]), (4, [0, 27, 81, 189, 405]), (10, [0, 27, 81, 108, 189, 243]), (6, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475])], 0x10412800008001000104048240000000000000000000000000000000000000000000000000000000080040040002000201100040100401000000000000000000000000000000000000000000000000000000000000000400001004000c0004000200002e04020080100001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH85 : gridH85.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R085
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need85 : Fin 14 → ℕ := ![143, 467775, 11, 1, 243, 1, 25, 20736, 7, 1, 243, 275, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base85 : Fin 14 → ℕ := ![360360, 467775, 11, 1, 8505, 1, 1575, 20736, 315, 1, 8505, 17325, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels85 : Panels := ⟨1, 315, 2110, [], 0x3ffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7ffffffffffffffffffffffffffffffffffffffffffffbffbbbbbbffffea8aaaaaaaaaaa8a8aa88, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]), (0x4004444440000157555555555557575577, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs85 :
    Inputs 5443200000 840 209 1080000 1386450 2 0 need85 base85 gridL85 gridH85 panels85 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows85 : panels85.ok gridL85.out gridH85.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected85 : Needed14_85 :=
  bands doneL85 doneH85 inputs85 rows85
    (xs := needed14_85) (by decide +kernel)

end SunCheck14
end

-- Raster14R086
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL86 : Grid := ⟨5, 1159, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 223, 224, 239, 251, 255, 269, 279, 299, 314, 319, 323, 335, 349, 399, 404, 419, 447, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 809, 863, 944, 959, 1007, 1079, 1119]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 47, 49, 55, 62, 63, 69, 71, 74, 89, 95, 104, 107, 111, 125, 134, 161, 174, 188, 191, 223, 224, 251, 255, 279, 287, 299, 383, 447, 479, 503, 524, 671, 674, 699, 719, 755, 767]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 31, 34, 35, 39, 41, 44, 47, 55, 59, 63, 69, 71, 89, 111, 143, 188, 242, 251, 255, 269, 279, 287, 314, 319, 323, 377, 383, 404, 419, 431, 447, 479, 511, 539, 566, 629, 639, 647, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1133, 1151]), (5, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 719, 767, 809, 839, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0xfffffe800bfffffffffffffffffffffffffffff00000000000000000000000000001fffffa002ffffffffffffffffffffffffffffec000000000000000000000400000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000003ffffffffffffffffffffffffffff0000017ff400000000000000000000000000004fffffffffffffffffffffeffffffe000005ffd000000000000010000000000000003fffffffffffffffffffffbffffff0000017ff40000bffa000003ffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000010000000000000003fffffa013 2772 0x4000000000000000000000000000000000000000000000ffffffffffffefffffffffffffffffffffffefffffd0017fffff00000000004000000000000000000000000000000000fffffe800bffefffffeffeffffffff7ffeffffb00000000000010000000000000000000000010000400000400410000000000400013ffffffffffffbfffffffffffffff0000017fb40000000000000000000000000000400000000000010000000000000003fffffa012fffbfffffbffbeffffffdfffbffffc0000000000004000000000000000000000004000000000000004000000800000004ffffffffffffffffffffffffffffc000005ffd00042ffe8400410000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL86 : gridL86.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH86 : Grid := ⟨12, 1750, (10, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1673]), [(2, [0, 33, 99, 132, 198, 231, 297, 429]), (0, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (8, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 635]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 319]), (12, [0, 11, 22, 33, 44, 55, 319, 341, 429, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 220, 297, 319, 341, 374, 385, 429, 451, 484, 605, 649, 682, 693, 1144])], subDigits 0x21a010082a00682c1802124a20062838b002918c1185c4c4caa0806367906ac4e2e8b662f9c070235e2e3821a9ea1894f67c1e0e6f874e823777a6533bab3f0db231ae8ac1c1d5defeec6aedffdeb961ffe95e3ae2f7a94f35dbefa6cf6fe8c765963789b37bdaa49b75efb44dd8df634efd7ffdf777ee7fa97fbffef497fbf9d8fdbffdfd7effe737ff7e9bfebfbc7fffff57bddbd9fdfeedffffbfb6fc7bdddbfaefba6f7fa7bfdfceefcff7df6fffeeffb7f7d7fbdb7dfff7cde7ddf8eefbfe7ff7dfffffd837feffeeeffffdfffbfdffdffffffbffffff7fffffb7bffddffddfbfffffddfffff7fffdfffffe7ffeffffbfffffffffffffffffafffffffdfffffffffdfffffffffffdffbffffffffeffffffffffffffffffbff7fff7fffffffffffffffffffffffffffeffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 17356 0x4000010000000000000000000000000000008000020080820000000800000000444020010040c04000020000000000302000408030e0a050880203260408a9118882527ca1506214c1231382aa9c2ac3d568aef1abbcabfad5bb8f727ecde5fbbdf7bef75abf7bfaffdbbcff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH86 : gridH86.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R086
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need86 : Fin 14 → ℕ := ![143, 11, 891, 89600, 1, 27, 1, 1, 675, 1, 7, 456192, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base86 : Fin 14 → ℕ := ![38610, 2970, 8910, 89600, 1, 270, 1, 1, 1350, 1, 1890, 456192, 2970, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels86 : Panels := ⟨1, 270, 4636, [], subDigits 0x4 20340 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x800000000000000000000000000000000000000, [17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 31, 38]), (0x7ffffe800bffef4005effef8000000000000000, [17, 18, 20, 21, 24, 25, 26, 27, 28, 29, 37, 38]), (0x4000000000000000, [17, 19, 20, 24, 25, 26, 27, 28, 29, 31, 37, 38]), (0x100000100100000000000100000, [18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 37, 38]), (0x3ffffffffffffbffffffffbffffff0000017fb400000000000000000000000000000, [18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32]), (0x4000000000000000000000000000000000000000000000, [18, 19, 21, 22, 25, 26, 28, 29, 32, 33, 34, 36]), (0xbffa000003ffffff7ffeffffb, [18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 37, 38]), (0x800000000, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38]), (0x4000000000000000000000004000000000000000000000000000000, [20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]), (0x4, [22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 36, 38])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs86 :
    Inputs 5443200000 840 277 1080000 5420893 4 0 need86 base86 gridL86 gridH86 panels86 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows86 : panels86.ok gridL86.out gridH86.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected86 : Needed14_86 :=
  bands doneL86 doneH86 inputs86 rows86
    (xs := needed14_86) (by decide +kernel)

end SunCheck14
end

-- Raster14R093
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL93 : Grid := ⟨6, 1182, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 215, 223, 251, 255, 279, 299, 314, 319, 323, 335, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 959, 1007, 1049]), [(4, [0, 4, 5, 7, 27, 59]), (1, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 26, 27, 31, 34, 39, 41, 44, 47, 53, 55, 59, 79, 80, 104, 161]), (0, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 553, 560, 623, 665, 693, 749, 833, 889, 938, 1001, 1043, 1113, 1127]), (6, [0, 1, 2, 4, 5, 6, 8, 9, 14, 15, 17, 20, 26, 29, 34, 39, 44, 53, 62, 63, 69, 80, 89, 95, 104, 107, 119, 125, 127, 134, 139, 159, 161, 167, 179, 188, 209, 223, 255, 279, 323, 359, 383, 404, 419, 447, 479, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151])], subDigits 0x1 6984 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000007fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL93 : gridL93.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH93 : Grid := ⟨11, 1636, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), [(9, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085, 1225]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 255, 279, 319, 447, 511, 559, 895, 1119]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529])], addDigits 0x40000100040408000000444002032020400011300040808002000c00802002008000881002300408c0100080c0800222080901b1120280ca0101680402883004204418131162284080e108260428845342504009a028a404c80c02086d04088430e544729b0222584c3841248284088a1040244509b1002684c08c3226688788b0364784d89b21a2cc4d91d32e0444f8bd33c23c4b29f11aa484d03d12ee6dd78bf736efd4d39b636e6d4d9ad37ea6dcf9af43665ccfa9b23aa3ddd98f31eafdce9be57ee7cdf2bf77eaa14ebbd53aef5debaf53aaf5df29931aa79c5bad17ce7dffbbe7726ddcfbbb7be6a5df9df37cefdef9bf37ee7ccfa9f3be6f9cf9dd37ee7defbbf5bef7cff39f7feef5ffbff76eefdbfbb377effdfbbbf7deedddfbfd7fefedef9ff7fef7d5fbff3feefddfbff7fefedffbbf7feffdffbff7feff9ffbff7feafdffbfc57effdffbdb7fe6fdefbfd37effcefbff7feffcffbff7feffdffbff7fef7dffbff77effdffbff7beffdffbdf7fef7dffbff7feffdffbff7feffdffbff7feffdffbff5feffdffbff7feffdffbdf7feffdffbff7feffdffbff7fe7fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7deffdffbff7feffdffbff7feffdffbdf7feffdffbff7fef7dffbff7feffdf7bff7feffdffbff7feffdffbff7feffdffbff7fe7fdffbff7feffdf7bff7feffdffbff7feffdffbff7feffdffbfd7feffdffbff7feffdffbff7feffdf7bf77feffdffbff7feffd7fbff7feffdffbff7feffdffbff7deffd7fbff7feffdffbff5fe7fdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdff9ff7feffdffbff7deffdffbff7deffdf7bff7feffdffbff7feffdffbfd7feffdf7bff5feffdffbff7feffdffbff7feffdf7bff7feff5ffbff7deffdffbff7feffdffbff7feff5f7bff7feffdffbff7feffdffbff7feffdffbff7feffd7f9ff7feffdffbff7feffdffbff7feffd7fbff7feffdf79ff7feffdffbff7deffdffbff7feffdffbff7feff5ffbff7feffdffbff7feffdffbff5feffdffbff7deffdff9ff7feffdf7bff7feffdffbff7deffdffbff7feffdffbff7feffdffbbf7fe7fd7fbff7feefdf7bff7feffdffbff77effdf7bff7feffdffbff7feff5ffbff7feffdffbff7feffdf7bff77eefdffb9f7de7fdff9bf7feffdd7bff7fe6fdffbbf75eff5dfbbf7feffdf79ff77eefdffbbf77eff5dfbbd7feefdf7bff7feef5ffbbf77effddfbbd7feefddfbbf77eef5dfbbf75eefddfbbf7feefddfbbf77eefdffbbf77eefddfbbf77eefddfbbf55ee7ddfbbf75eef5dfb9d77eefdd7bbf77eefddfbbf756ef5dfbbf77eefddf9bf77eef5d7bbf77eefdd79bf77eefddfbbd77eefddfbbf75eefddfbbd77eafdd7bbf57eef5dfb9f77eef5dfb9f75eefdd5bbd57eefddfbbf75eefddfbad77eefddfbbf77e675dfbbf75eedddfb9f77eeeddfbbf73eefddfbbf75eefddfb9f77eefdd79bd77eefddfbbf77eefddfbbf77eefdd7bbf75eefdd7bbf75eefdcfbbf77eefdc7bbd77cefddfa9f77eefddfbbf77eefddfbbd77eefddfb9f77eefddf93f77eefdd7bbf77ee7ddfbbf77eefddfb9f77eefddfbbf77eefddfbbf77eefddfbbf77eefddfbbf77eefddfb3f75eefddfbbd77eefddfbbf77eeeddfbbf77eefddfbbf77eefddfbbf77ee7ddfbbf75eef5dfb9f77ea7dd7bbf73e67ddfb9f77eaf55fb9f73eefddfbb773e6fddfbbf77eefddfbbf77eafdd7bbd77eef5df3bf77eef5d7bbf77eefddfbbf77e6fdcfbbf77eefddf9bf77ee7dcfbbf73eefddfa9f77eef5dfb1f77ee7ddfbbf77ecfddfbbf55eefddfb9f77eefdc73bf77eefddfabf71ee7dcf9bd73ee7dd7bbf73ee7d5fb9f71e6fdcfbbf73eefddfbbf77ea7ddfb3f73ee7d4fb9f77eefdcfbbf73ee75cfbbf73eefddfb3f77ea7ddfbbf73eefdcfb9f77ee7dcfb9f73ee7d4fbbf73ee7ddfb9f73ee7d4fb9f73eafd4fbbf77ea7dcfabf71ee7d4fb9f73ea7d4fbbf73ea7ccfa9f73eefd4fb9f13ea7dcfb9f53ee7ccfa1f53ee7d4fa9f73ea7d4f19f53ca7dcfa9f53ee7dcfa9b73ee7cc7b9f73ea7d4fa9f53ea7d4f89f53ea7dcfa9f53ea7dcea9f51e67d4fa9b73ea7c4fb9f73ea7c4fa9f53627d4f88b53ea7d4da9f53e26dcda9f51ea7d4fa1f73ea7d45a9f53ea7d4fa9f53e27d4fa9f53ea7d4da9f53ea7d4fa9f53ea6d4fa9f13ea7d4da9f53e23d4fa9f53ea7d0f09f13ea7d4f89d53ea7c4fa9f53ea7d4fa9b532a7d4da9d53ea254da9f13ea6d4fa9f53ea6c4da9f13e27d4fa9f13627d4f89f536a7d4d89d53ea6d4da9f136a7d4fa9b12ea7c4fa9f53ca6d4fa9f536a754f89b53ea7c4da9f53e26d4fa9b1362744fa9b11ea784d89f53c26d49a9e13e2794229f52ea7949a9d53c26548a99132a4446a8b13a2644589d13a22c4c88b1122644d89913627c4d89b13226c4c89b13626c4d89b13226c4d89b03e26c4da8b13626c0f09b12ea384da9d53e26d4ca9a13224844a9b13627c4d8995162644888b13624c4d09b1362604d89111826c46a8a112a444581b12222c4589913022c4c88a1362444008a13222c458901122244c89b1022640d0891322644c8991122644c89811226c4489a10622c458981342284c80a01620c4c80913226c4d89913026448899130264448991302044481a1320280480a1122000408a100020048880202004c80802220004089102220440810002204800801024004008100220048881102004480811220444809112204048891302244c8081302040408812000004000000020000880102004400010200000801002020008800102204400811202004001002000000800000204000001002004 868 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH93 : gridH93.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R093
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need93 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 691200, 1, 1, 27, 1, 175, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base93 : Fin 14 → ℕ := ![3575, 1485, 4455, 7, 1, 691200, 1, 1, 135, 1, 4725, 4455, 1485, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels93 : Panels := ⟨1, 135, 224406, [], subDigits 0x1 19304 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1675, 1678, 1679, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs93 :
    Inputs 5443200000 840 235 1080000 5485213 3 1 need93 base93 gridL93 gridH93 panels93 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows93 : panels93.ok gridL93.out gridH93.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected93 : Needed14_93 :=
  bands doneL93 doneH93 inputs93 rows93
    (xs := needed14_93) (by decide +kernel)

end SunCheck14
end

-- Raster14R097
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL97 : Grid := ⟨6, 1196, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 43, 46, 48, 52, 54, 58, 61, 62, 68, 70, 73, 79, 82, 88, 94, 98, 103, 106, 110, 124, 126, 133, 138, 142, 148, 158, 160, 166, 173, 178, 187, 190, 198, 208, 214, 223, 241, 250, 254, 268, 278, 286, 298, 313, 318, 322, 348, 376, 382, 398, 403, 430, 446, 448, 484, 502, 510, 523, 538, 558, 565, 574, 598, 628, 638, 646, 670, 673, 698, 718, 754, 766, 798, 808, 838, 862, 894, 898, 943, 958, 970, 1006, 1048, 1078, 1118, 1132, 1150]), [(3, [0, 3, 5, 7, 11]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749, 833, 889, 1001, 1043, 1113, 1127]), (0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 14, 15, 19, 20, 23, 26, 29, 31, 34, 35, 44, 59, 62, 71, 134, 179, 188, 223, 242, 335, 404, 503, 511, 566, 639, 647, 767, 809, 863, 895, 944, 971, 1007, 1023, 1079, 1119, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 62, 63, 69, 79, 80, 83, 89, 104, 107, 119, 127, 134, 139, 143, 159, 179, 188, 242, 255, 314, 319, 323, 359, 377, 383, 404, 447, 485, 503, 511, 539, 559, 566, 575, 639, 647, 719, 755, 809, 944, 959, 1007, 1023])], subDigits 0x4 7084 0x200000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL97 : gridL97.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH97 : Grid := ⟨11, 1507, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 209, 220, 297, 319, 341, 374, 385, 429, 451, 484, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397]), [(1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 115, 135, 175, 205, 235, 275, 310, 315, 355, 415, 475, 555, 625, 715]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 223, 255, 279, 319, 447, 559]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 297, 319, 341, 374, 429, 451, 517, 605, 649, 682, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397])], addDigits 0x20000000000000802800002 16356 0x8002000003008000008000000000000000000000000000000000000020000080000220803086208088b28a831a78ca78cc29603c2302f10a00c23825082490508211ac63c2294717e21ceb9a60ee71cf61273ce7b4c79e729e334b580f08c0bc0380308a00c010341021242b08d08059c578033ae6bc209e737a00cfb9a408279c978033ac7bc228f33de384bb8ad2966fcf704f38e4fc539d73fe73c6b9fe0da5dcdf9473ee7dc778c73fe298bb9ef2de7dcf797d3ce7fcef9d73fe7bcff9bf3ce7dcff9ef3de7bcc79ff3de3fcff9ef29e7bcb798f3fe6bc679db3de118af0be09e7dc9f05d3ea5f83b8f72de19cbb97f0de1dcff97f3ee3fcff9e73fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe5bcff9ff3fe7fcff8ff3fe7fc7f9ff3de5bcff9ff3de7dcff9ff3fe7fcff9ff3fe7fcfb9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcfb9ff3fe5fcff9ff3fe7bcbf9ff2fe3fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcbf9ff3fe7dcff9ff3de7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3de7fcef9ff3ee7fcff9ff3fe7fcbf9ff3fe7fcff9ef2fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe7bcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7bcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcf79ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ef3fe7fcff9ff3fe7fcff9ff3de7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff1fe7fcfb9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcff9ff3fe7fcfb9ff3fe7fcfb9ff3fe6fcff9e73fe7fcbf9ff3fe7fcff1ff2fe7f87f9ff3fe7fcff9ff3fe5fcff9ff3fe7fcff9ff37e7bcfb9ff3fe79cd39ff3de7fcff9fd3767bcfa9bf3fe75cdf9df3fe7d87f97d3fa39cff8bf2de3fcdb1ff3ee6dcf79771ec3fcfb9c73e6794fb98f3ce6586f9f734632cbb9a639e59cd69872ce6dcf797537433caf9bd09c13cf608d28a674858571ee72cbb1d708451c9384f3ca4d8579e736a68cb38b731e5908598729a4444496b338224e299c0141546204508c7103104704c010729a0142604f091008a1408005020a108a28101021044000000801004004000000000010000040000008000000003008000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH97 : gridH97.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R097
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need97 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base97 : Fin 14 → ℕ := ![146432, 1485, 4455, 675, 1, 135, 7, 1, 691200, 1, 2, 4455, 1485, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels97 : Panels := ⟨1, 135, 208239, [], subDigits 0x1 17556 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs97 :
    Inputs 5443200000 840 232 1080000 5934917 4 1 need97 base97 gridL97 gridH97 panels97 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows97 : panels97.ok gridL97.out gridH97.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected97 : Needed14_97 :=
  bands doneL97 doneH97 inputs97 rows97
    (xs := needed14_97) (by decide +kernel)

end SunCheck14
end

-- Raster14R102
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL102 : Grid := ⟨13, 1604, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 188, 191, 199, 209, 215, 223, 224, 242, 251, 255, 269, 279, 299, 314, 359, 399, 419, 539]), [(7, [0, 512, 1024]), (0, [0, 143, 715, 858, 1144, 1287, 1573]), (13, [0, 143, 286, 572, 715, 858, 1144, 1287, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 253, 264, 286, 297, 781]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 19, 20, 23, 24, 26, 27, 29, 31, 34, 62, 95, 104, 111, 119, 125, 127, 134, 139, 143, 161, 167, 174, 179, 191, 314, 349, 377]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 39, 41, 44, 49, 59, 62, 74, 79, 80, 83, 95, 99, 104, 134, 199, 251, 255])], subDigits 0x80929b6db6db74db7ff5dfdff5ffffffffffdfffffffffffeffffeffffffffdb24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffff7f6d649249248b24800a20200a00000000002000000000001000010000000024dbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffdfdb5924924922c920028808028000000000080000000000040000400000000936ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6dbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f6d649249248b24800a20200a00000000002000000000001000010000000024dbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080929b6db6db74db7ff5dfdff5ffffffffffdfffffffffffeffffeffffffffdb240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001012536db6db6e9b6ffebbfbfebffffffffffbfffffffffffdffffdffffffffb648000000000000000000000000000000000000000000000000000000000000008000088aebb7ffffffffffefedac92492491649001440401400000000004000000000002000020000000049b8 5716 0x40494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed920000000000000000000000000000000000000000000000000000000000000020000222baedfffffffffffbfb6b249249245924005101005000000000010000000000008000080000000126e000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL102 : gridL102.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH102 : Grid := ⟨10, 1631, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 484, 517, 649, 693, 869, 979, 1045, 1309, 1397, 1573]), [(0, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 1023]), (3, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023]), (7, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 383, 575]), (2, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 287, 383, 511, 575, 1023])], subDigits 0x33f0fefffffffdffbfffffff7f7fff607f7fdf77556d77557557755755775b55777ff5ffffffffffffffffffffffffffffbfafe6e777dd17b7df7faf7fff6f3f7fdfdf77ff7fbfffffdf9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14796 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000000000000000000011000100010000010000000001000000000000000008001000001050000000000000010000000210011000101080010000100480000a1309050a02928201000800029089020b0613000402939107100b2880800c83c20003c003a02b0000a202c020100020008b48a202686e7223623b6232fbbbf233f7bbfbb2f3bffbb6fbbffebafc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH102 : gridH102.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R102
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need102 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 1, 256, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base102 : Fin 14 → ℕ := ![143, 11, 31185, 1, 945, 945, 1, 256, 945, 945, 1, 31185, 10395, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels102 : Panels := ⟨1, 945, 3082590, [], subDigits 0x8 19476 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1fffffffbfb6b249249245924005101005000000000010000000000008000080000000126dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffddd45120000000000040494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed92000000000000, [3262, 3263, 3264, 3265, 3266, 3267, 3274, 3275, 3276, 3277, 3279, 3281]), (0x40494db6db6dba6dbffaefeffaffffffffffeffffffffffff7ffff7fffffffed920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124800000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3274, 3276, 3281, 3283]), (0x20000222baedfffffffffffbfb6b249249245924005101005000000000010000000000008000080000000126dedb7ffffffff, [3263, 3264, 3265, 3266, 3267, 3268, 3274, 3275, 3276, 3277, 3279, 3281])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs102 :
    Inputs 5443200000 840 121 1620000 558396 0 2 need102 base102 gridL102 gridH102 panels102 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows102 : panels102.ok gridL102.out gridH102.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected102 : Needed14_102 :=
  bands doneL102 doneH102 inputs102 rows102
    (xs := needed14_102) (by decide +kernel)

end SunCheck14
end

-- Raster14R103
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL103 : Grid := ⟨13, 1604, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 63, 69, 74, 79, 83, 95, 99, 104, 107, 111, 127, 134, 139, 159, 174, 199, 223, 242, 251, 255, 269, 279, 287, 314, 359, 383, 399, 511, 639]), [(6, [0, 512, 1024]), (0, [0, 143, 286, 858, 1001, 1144, 1287, 1573]), (13, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 253, 264, 286, 297, 341, 385, 429, 517]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 31, 44, 62, 80, 119, 134, 143, 161, 314, 359, 566]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 39, 41, 44, 47, 49, 55, 62, 63, 69, 71, 74, 99, 104, 107, 119, 127, 143, 159, 174, 191, 223, 224, 239, 251, 255, 269])], subDigits 0x822b9ddddceedefffebfffafffffeffefeffffffffffdf7ffffffffffffff766440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208ae777773bb7bfffafffebffbffaffbfbffffffffff7dffbffffeffffffdd99100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004444000000007ffffffefba8c44446224200028000a0020028020200000000004100200000800000113377ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddddffffffffffffffff7dd4622223112100014000500000100101000000000020800000000000000899bbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeeffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffdf75188888c448400050001400000400404000000000082000000000000002266efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dd4622223112100014000500000100101000000000020800000000000000899bbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000400100000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822b9ddddceedefffebfffafffffeffefeffffffffffdf7ffffffffffffff76644000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104573bbbb9ddbdfffd7fff5fffffdffdfdffffffffffbeffffffffffffffeecc88000000000000000000000000000000000000000000000808000000000104000000105b7b77ffffffffffefba8c44446224200028000a0000020020200000000004100000000000000113378 5716 0x4115ceeeee776f7fff5fffd7fffff7ff7f7fffffffffefbffffffffffffffbb3220000000000000000000000000000000000000000000002020000000000410000000416deddfffffffffffbeea31111188908000a00028000008008080000000001040000000000000044cde000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL103 : gridL103.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH103 : Grid := ⟨10, 1631, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 484, 517, 649, 693, 869, 979, 1045, 1309, 1397, 1573]), [(0, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 1023, 1287]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 1023]), (3, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639, 1023]), (7, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 383, 575]), (2, [0, 1, 2, 3, 5, 7, 8, 11, 15, 17, 23, 31, 35, 47, 63, 71, 95, 127, 143, 191, 255, 287, 383, 511, 575, 1023])], subDigits 0x33f0fefffffffdffbfffffff7f7fff607f7fdf77556d77557557755755775b55777ff5ffffffffffffffffffffffffffffbfafe6e777dd17b7df7faf7fff6f3f7fdfdf77ff7fbfffffdf9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffbfffffffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 14796 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000000000000000000011000100010000010000000001000000000000000008001000001050000000000000010000000210011000101080010000100480000a1309050a02928201000800029089020b0613000402939107100b2880800c83c20003c003a02b0000a202c020100020008b48a202686e7223623b6232fbbbf233f7bbfbb2f3bffbb6fbbffebafc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH103 : gridH103.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R103
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need103 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 189, 256, 1, 27, 5, 1, 891, 77, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base103 : Fin 14 → ℕ := ![143, 11, 31185, 1, 945, 945, 256, 1, 945, 945, 1, 31185, 10395, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels103 : Panels := ⟨1, 945, 3082590, [], subDigits 0x4 19476 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1fffffffbeea31111188908000a00028000008008080000000001040000000000000044cddfffffffffffffffffffffffffffffffffffffffffffffdfdffffffffffbefffffffbe92122000000000004115ceeeee776f7fff5fffd7fffff7ff7f7fffffffffefbffffffffffffffbb322000000000000, [3262, 3263, 3264, 3265, 3266, 3267, 3274, 3275, 3276, 3277, 3279, 3280]), (0x80020000000000000000000800002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3273, 3274, 3276, 3280, 3283]), (0x4115ceeeee776f7fff5fffd7ff7ff5ff7f7fffffffffefbff7ffffdffffffbb3220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888800000000, [3263, 3264, 3265, 3266, 3267, 3268, 3271, 3274, 3276, 3281, 3283]), (0x2020000000000410000000416deddfffffffffffbeea31111188908000a00028000008008080000000001040000000000000044cdd7777ffffffff, [3263, 3264, 3265, 3266, 3267, 3268, 3274, 3275, 3276, 3277, 3279, 3280])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs103 :
    Inputs 5443200000 840 226 1620000 558141 0 2 need103 base103 gridL103 gridH103 panels103 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows103 : panels103.ok gridL103.out gridH103.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected103 : Needed14_103 :=
  bands doneL103 doneH103 inputs103 rows103
    (xs := needed14_103) (by decide +kernel)

end SunCheck14
end

-- Raster14R104
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL104 : Grid := ⟨12, 1266, (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 119, 125, 127, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 251, 255, 269, 279, 287, 335, 559, 575, 755, 767, 863, 895, 959]), [(9, [0, 175, 350, 525, 875]), (12, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (0, [0, 11, 33, 44, 66, 88, 253, 440, 572, 594, 671, 682, 748, 770, 803, 858, 869, 902, 968, 1034, 1078, 1133, 1166, 1210]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 161, 167, 179, 188, 191, 209, 255]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 242, 255, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 575])], subDigits 0x40000000000000000000400000000000060000c010000020800004040829269b6db6d9bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff814000400400601400000002000444014808402480214250050041488001a840014020802000000080204100004006084000a800a4426800c020242804068843240001020004060004000208228200220240040045a0c20000004804884d24404404004142126584024844908 11680 0x14000400400601400000002000444014808402480214250050041488001a840014020802000000080204100004006084000a800a4426800c020242804068843240001020004060004000208228200220240040045a0c20000004804884d2440440400414212658402484490014000400400601400000002000444014808402480214250050041488001a840014020802000000080204000004002084000a800804220004020242804020842240001020004040000000000200000200000000004800000000000000844200000040001021220800240040040000000000000000000400000000000060000c010000020800004040829269b6db6d9c000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL104 : gridL104.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH104 : Grid := ⟨10, 1751, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 341, 374, 429, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(3, [0, 25, 75, 150, 175, 325, 375]), (5, [0, 16, 32, 48, 112, 160, 192, 272]), (0, [0, 33, 99, 132, 198, 429, 495, 627, 792, 891, 1122, 1287, 1617]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287, 1617]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279]), (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 203, 245, 273, 308, 329, 343, 413, 497, 518, 553, 623, 693, 833, 1001, 1043, 1253, 1393, 1568, 1673])], subDigits 0x200032020a600941880288038008004368062e006a05c8008a02a55a3809c825c8ac3ae89a582c1901a030e0abe921402ae1a805cdc28487366d20a2a00f08d220fa18ba32132e7778c39ebb2c9fea7e29e765bf773cfe16cf27fd39f1cefea9f6f19e3e7ff27de6f96f4fbddbcbe2bfff1fcfefdafe7cff6fef9fdfcbfffbfefb7de6ff7cef76ffebf1abfbbbff3dffffff7e7fffb7fffff7efdaf7fff7fffff7fdffffeff6ffffdfffffffefffefffffdffffef7ffefef7dffffffffffffffff7ffffffffffbeffefffffffbfffffffffffe 15304 0x200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000200002000000400040020000200000020040000118220000440004000a400400071802040600c1001408201080040808408310040408984000401080802d5010041187944208058038903500874248a79b21aa6b83bc84a001d442e423fcb3f0db7a7cd0b0cc62cbc06764ef043fee7d6cff077afde9c7ed6d85cfc7fd8f7897fa0db939ec8bd9cd7601ed79bf471f86bf98cb619e735daa4995cbb326c1ecdfb6aab63ef557914e7a9bf81f7cfecc1ffe74e4e5ee535e5afc6fed4de73ff72574d7f9bcd336dec7cbdffbef7fed5f7fdfebb7ffb7fdff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH104 : gridH104.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R104
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need104 : Fin 14 → ℕ := ![3575, 11, 891, 7, 1, 675, 1, 256, 27, 1, 175, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base104 : Fin 14 → ℕ := ![3575, 22, 28512, 6048, 1, 21600, 1, 6912, 864, 1, 175, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels104 : Panels := ⟨1, 864, 3027005, [], subDigits 0x2 20492 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7d7fff7ff7ff3fd7ffff7ffbfff777fd63ef7e36dfbd7b1ef5ff7566efaca24924120c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3518]), (0x28000800800c028000000040008880290108049004284a00a0082910001108000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3503, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518]), (0x800000000000000000008000000000000c000180200000410000080810500d36d96db27fbffffffeffbf7dffff7ff3ef7ffeaffeb77b2ffe7fbfb7aff7f2ef79b7fffdfbfff7f3fff7fffbefbafbffbbfb7ff7ff74be7bffffff6ff6ef65b77f77f7ff7d7bdb34f7fb6f76df, [3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3518, 3519]), (0x200000008000000000048009001000000000009000200000000000004000800041005040004048008008241840000009009001208808800008080008a0800108120, [3504, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519]), (0x2400002000100400000010040800000800410800150010084400080404850080410844800020400080800000000004000004000000000090000000000000010884000000800020424410004800800, [3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs104 :
    Inputs 5443200000 840 25 1620000 669783 1 2 need104 base104 gridL104 gridH104 panels104 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows104 : panels104.ok gridL104.out gridH104.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected104 : Needed14_104 :=
  bands doneL104 doneH104 inputs104 rows104
    (xs := needed14_104) (by decide +kernel)

end SunCheck14
end

-- Raster14R105
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL105 : Grid := ⟨13, 1239, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 242, 251, 255, 269, 287, 314, 319, 323, 349, 449]), [(13, [0, 143, 286, 429, 572, 715, 858, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 4, 5, 6, 9, 19, 44, 55, 71, 119, 134, 143, 179, 287]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 385, 451]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 59, 62, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 127, 134, 139, 143, 149, 159, 161, 174, 179, 188, 199, 215, 223, 251, 255, 269, 279, 287, 314])], subDigits 0x1 13824 0x2202220000126e000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL105 : gridL105.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH105 : Grid := ⟨10, 1772, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 253, 264, 319, 341, 385, 429, 451, 484, 517, 605, 649, 759, 814, 869, 913, 1089, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(0, [0, 33, 99, 132, 198, 1122, 1287, 1617]), (5, [0, 16, 32, 48, 112, 160, 192, 272, 832]), (2, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1085]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 625]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 111, 139, 159, 174, 223, 279]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 159, 174, 199, 223, 349])], subDigits 0x4010104035604053121554cf75d546555755d454744f5dcd1dcfe7ff86ff7fcffff9fffbeffffdf9fdffdff3fdffdffffdfffffffdfffffff7ffdf7dffdfffffff7ffffffffffffffffffffff7fffffffffff7ffffff77fff7fffffffff7ffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffeffdfffffffffffffffffdfffffffffffffffdffffffffffffff8 16012 0x20000000000000000000000000000020000000000000000000000000000000040000000000210002000000000000000040000000000000000000000000200000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002000800000000000000000000000000000c00000012080002100028987c1091030c5ef5cf779dff5bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH105 : gridH105.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R105
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need105 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 1, 256, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base105 : Fin 14 → ℕ := ![143, 11, 28512, 1, 30240, 864, 1, 6912, 864, 4320, 1, 6237, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels105 : Panels := ⟨1, 864, 3062016, [], subDigits 0x4 20852 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfdddffffed92000000000000000000000000000, [3544, 3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559]), (0x2202220000126dfffffffffffffffffffffffffff, [3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs105 :
    Inputs 5443200000 840 241 1620000 461024 0 2 need105 base105 gridL105 gridH105 panels105 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows105 : panels105.ok gridL105.out gridH105.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected105 : Needed14_105 :=
  bands doneL105 doneH105 inputs105 rows105
    (xs := needed14_105) (by decide +kernel)

end SunCheck14
end

-- Raster14R106
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL106 : Grid := ⟨13, 1238, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 89, 95, 99, 104, 111, 125, 127, 139, 143, 159, 161, 167, 174, 188, 191, 199, 223, 224, 239, 242, 251, 255, 279, 287, 299, 319, 335, 349, 383, 399, 431, 449, 485, 503, 524, 539, 647, 674, 755, 809]), [(0, [0, 143, 286, 429, 715, 858, 1001]), (13, [0, 143, 286, 429, 572, 715, 858, 1001]), (10, [0, 1, 2, 3, 5, 8, 18, 43, 46, 61, 103, 124, 126, 133, 142, 158, 173, 187, 190]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 374]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 119, 125, 134, 143, 149, 159, 161, 167, 179, 188, 199, 209, 223, 239, 251, 255, 269, 279, 377, 383, 431])], subDigits 0x4 13812 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL106 : gridL106.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH106 : Grid := ⟨10, 1772, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 187, 220, 253, 264, 297, 319, 341, 429, 484, 517, 539, 605, 649, 682, 759, 781, 869, 979, 1045, 1144, 1221, 1309, 1375, 1529, 1573, 1639]), [(0, [0, 33, 99, 132, 231, 1122, 1287, 1617]), (4, [0, 16, 32, 48, 112, 160, 192, 272, 832, 1392]), (2, [0, 35, 70, 105, 175, 245, 280, 385, 525, 595, 805, 1225]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174]), (7, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 555]), (6, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 111, 139, 159, 174, 199, 279, 399])], subDigits 0x105024405050016350c710d54614575df45563565dd55dcd5cdff563dfdfbfedbfd9ffffffffefffbefdfdfffffbfffffff7fdffffdffff7ffffffffffffff7ffffbfffffffffffffffdffffffffffffff7fbfffff7fffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffffffffffffffffff7fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 15276 0x2000000200000400000000000000000000000200000040a0000005000000100800000000010000500000020000000020000000000000000000000080400000000000000000400000000000000000000000000000000000000000000000000000000008000000000000200000000000200000040004000800000808002000504884122d91986e744b650c7f59ffdfefff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH106 : gridH106.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R106
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need106 : Fin 14 → ℕ := ![143, 11, 891, 1, 35, 27, 256, 1, 27, 5, 1, 6237, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base106 : Fin 14 → ℕ := ![143, 11, 28512, 1, 30240, 864, 6912, 1, 864, 4320, 2, 6237, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels106 : Panels := ⟨1, 864, 3062026, [], subDigits 0x1 20836 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3545, 3546, 3547, 3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs106 :
    Inputs 5443200000 840 346 1620000 454113 0 2 need106 base106 gridL106 gridH106 panels106 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows106 : panels106.ok gridL106.out gridH106.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected106 : Needed14_106 :=
  bands doneL106 doneH106 inputs106 rows106
    (xs := needed14_106) (by decide +kernel)

end SunCheck14
end

-- Raster14R107
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL107 : Grid := ⟨10, 1188, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 95, 99, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 191, 199, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 404, 485, 511, 671, 799]), [(0, [0, 1001]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 26, 27, 29, 31, 34, 41, 44, 47, 53, 59, 62, 69, 80, 89, 104, 134, 139, 188, 209, 242, 314, 404, 566]), (4, [0, 1, 2, 5, 6, 7, 13, 39, 41, 44, 62, 63, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 383, 431, 447, 479, 503, 511, 559, 566, 575, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 62, 63, 69, 74, 95, 104, 107, 119, 125, 127, 134, 139, 143, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 239, 279, 349, 377, 404, 419, 524, 559, 566, 647, 674, 755, 767, 799, 839, 863, 895, 899, 944, 959, 1007])], addDigits 0x400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000010000400000000000000400000010400000400000000010000400000000000000000000010010400000000010000400400410000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000010000000000000b80fffbffffffeffffbffffffffffffffbfffeffefbfffffbfffffffffeffffbfffffffffffffffffffffeffefbffbffffffeffffbffbffbeffffffffffffffffff000000000001000000000000000000010000000000000000000040041000000000040601000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffbffbfffefffffffffffffffffffeffffffffffffffffffffbffbeffffffffffbfffeffb4826ffffffffffffbffffffffffffffbffffffffffffffffffefffffffffffff07f 4832 0x4b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffd900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL107 : gridL107.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH107 : Grid := ⟨11, 1394, (0, [0, 11, 22, 33, 44, 55, 66, 77, 99, 143, 165, 209, 220, 253, 297, 341, 374, 429, 451, 484, 605, 649, 682, 759, 781, 869, 913, 979, 1045, 1144, 1221]), [(7, [0, 5, 15, 30, 35, 65, 75, 135, 155, 315]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 310]), (11, [0, 11, 22, 33, 44, 55, 66, 88, 220, 451, 682, 759, 869, 913, 979, 1045, 1144, 1221]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 111, 127])], subDigits 0x3afffdfff7ffffbfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 13668 0x8000000001000000000000001000010000002000040000400000400000008050008050000040001510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH107 : gridH107.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R107
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need107 : Fin 14 → ℕ := ![1001, 11, 891, 25, 1, 27, 1, 1792, 675, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base107 : Fin 14 → ℕ := ![1001, 11880, 35640, 5400, 1, 1080, 1, 1792, 5400, 1, 1, 35640, 11880, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels107 : Panels := ⟨1, 1080, 1505520, [], subDigits 0x1 15616 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x4b7d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1395]), (0xffffbffbfffefffffffffffffffffffeffffffffffffffffffffbffbeffffffffffbf9feffb480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1398]), (0x1000000000000000000010000000000000000000040041000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1399]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1400]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1394, 1401]), (0x26ffffffffffffbffffffffffffffbffffffffffffffffffefffffffffffff07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1398]), (0x400000000000000400000000000000000010000000000000b80fffbffffffeffffbffffffffffffffbfffeffefbfffffbfffffffffeffffbfffffffffffffffffffffeffefbffbffffffeffffbffbffbeffffffffffffffffff, [1395, 1400]), (0x40000001000040000000000000040000001040000040000000001000040000000000000000000001001040000000001000040040041000000000000000000, [1395, 1401]), (0x40000000000000000000000000000000000000, [1395, 1402]), (0x40000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1395, 1403]), (0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1398, 1399])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs107 :
    Inputs 5443200000 840 217 1620000 741608 0 1 need107 base107 gridL107 gridH107 panels107 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows107 : panels107.ok gridL107.out gridH107.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected107 : Needed14_107 :=
  bands doneL107 doneH107 inputs107 rows107
    (xs := needed14_107) (by decide +kernel)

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
theorem item77_1 : Run 14 5443200000 (5443200000/6) 30005259 30017547 :=
  selected77 (needed14_77[1]) (List.getElem_mem _)
theorem item78_0 : Run 14 5443200000 (5443200000/6) 201910119 207454839 :=
  selected78 (needed14_78[0]) (List.getElem_mem _)
theorem item79_0 : Run 14 5443200000 (5443200000/6) 331420371 335374899 :=
  selected79 (needed14_79[0]) (List.getElem_mem _)
theorem item80_0 : Run 14 5443200000 (5443200000/6) 155119065 160517220 :=
  selected80 (needed14_80[0]) (List.getElem_mem _)
theorem item81_0 : Run 14 5443200000 (5443200000/6) 71986592 77717792 :=
  selected81 (needed14_81[0]) (List.getElem_mem _)
theorem item82_0 : Run 14 5443200000 (5443200000/6) 45342356 50880812 :=
  selected82 (needed14_82[0]) (List.getElem_mem _)
theorem item83_0 : Run 14 5443200000 (5443200000/6) 207761532 212931708 :=
  selected83 (needed14_83[0]) (List.getElem_mem _)
theorem item84_0 : Run 14 5443200000 (5443200000/6) 233083891 238686796 :=
  selected84 (needed14_84[0]) (List.getElem_mem _)
theorem item85_0 : Run 14 5443200000 (5443200000/6) 227780550 227842290 :=
  selected85 (needed14_85[0]) (List.getElem_mem _)
theorem item85_1 : Run 14 5443200000 (5443200000/6) 227912850 227958525 :=
  selected85 (needed14_85[1]) (List.getElem_mem _)
theorem item85_2 : Run 14 5443200000 (5443200000/6) 228020580 228059640 :=
  selected85 (needed14_85[2]) (List.getElem_mem _)
theorem item86_0 : Run 14 5443200000 (5443200000/6) 304679173 310073233 :=
  selected86 (needed14_86[0]) (List.getElem_mem _)
theorem item93_0 : Run 14 5443200000 (5443200000/6) 259627168 261891253 :=
  selected93 (needed14_93[0]) (List.getElem_mem _)
theorem item97_0 : Run 14 5443200000 (5443200000/6) 256719962 258864977 :=
  selected97 (needed14_97[0]) (List.getElem_mem _)
theorem item102_0 : Run 14 5443200000 (5443200000/4) 200419821 214986051 :=
  selected102 (needed14_102[0]) (List.getElem_mem _)
theorem item103_0 : Run 14 5443200000 (5443200000/4) 370519566 385084851 :=
  selected103 (needed14_103[0]) (List.getElem_mem _)
theorem item104_0 : Run 14 5443200000 (5443200000/4) 44548023 58875735 :=
  selected104 (needed14_104[0]) (List.getElem_mem _)
theorem item105_0 : Run 14 5443200000 (5443200000/4) 394282592 408898880 :=
  selected105 (needed14_105[0]) (List.getElem_mem _)
theorem item106_0 : Run 14 5443200000 (5443200000/4) 564350625 578976417 :=
  selected106 (needed14_106[0]) (List.getElem_mem _)
theorem item107_0 : Run 14 5443200000 (5443200000/4) 354721328 369146888 :=
  selected107 (needed14_107[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  exact ⟨⟨⟨⟨orient (d := 6) item77_1 (by decide),orient (d := 6) item78_0 (by decide)⟩,⟨orient (d := 6) item79_0 (by decide),⟨orient (d := 6) item80_0 (by decide),orient (d := 6) item81_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 6) item82_0 (by decide),orient (d := 6) item83_0 (by decide)⟩,⟨orient (d := 6) item84_0 (by decide),⟨orient (d := 6) item85_0 (by decide),orient (d := 6) item85_1 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 6) item85_2 (by decide),orient (d := 6) item86_0 (by decide)⟩,⟨orient (d := 6) item93_0 (by decide),⟨orient (d := 6) item97_0 (by decide),orient (d := 4) item102_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item103_0 (by decide),orient (d := 4) item104_0 (by decide)⟩,⟨orient (d := 4) item105_0 (by decide),⟨orient (d := 4) item106_0 (by decide),orient (d := 4) item107_0 (by decide)⟩⟩⟩⟩⟩
