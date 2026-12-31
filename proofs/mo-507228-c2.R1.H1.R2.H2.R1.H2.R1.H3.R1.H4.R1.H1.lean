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






















































































































































































































































def needed14_128 : List (ℕ × ℕ) := [(5283741,17271741)]

def Needed14_128 : Prop := Band 14 5443200000 840 391 1620000 needed14_128

def needed14_129 : List (ℕ × ℕ) := [(11276136,11734920), (12516840,12785544)]

def Needed14_129 : Prop := Band 14 5443200000 840 305 1620000 needed14_129

def needed14_130 : List (ℕ × ℕ) := [(2637801,17156025)]

def Needed14_130 : Prop := Band 14 5443200000 840 313 1620000 needed14_130

def needed14_131 : List (ℕ × ℕ) := [(3712279,16609207)]

def Needed14_131 : Prop := Band 14 5443200000 840 376 1620000 needed14_131

def needed14_134 : List (ℕ × ℕ) := [(6988974,17204046), (17209230,17349198)]

def Needed14_134 : Prop := Band 14 5443200000 840 281 1620000 needed14_134

def needed14_135 : List (ℕ × ℕ) := [(6884937,17546049)]

def Needed14_135 : Prop := Band 14 5443200000 840 331 1620000 needed14_135

def needed14_136 : List (ℕ × ℕ) := [(5598923,13504523)]

def Needed14_136 : Prop := Band 14 5443200000 840 262 1620000 needed14_136

def needed14_137 : List (ℕ × ℕ) := [(4293497,13551257)]

def Needed14_137 : Prop := Band 14 5443200000 840 70 1620000 needed14_137

def needed14_138 : List (ℕ × ℕ) := [(5766493,16495753)]

def Needed14_138 : Prop := Band 14 5443200000 840 277 1620000 needed14_138

def needed14_145 : List (ℕ × ℕ) := [(7817759,12771071)]

def Needed14_145 : Prop := Band 14 5443200000 840 352 1620000 needed14_145

def needed14_146 : List (ℕ × ℕ) := [(6635013,14332983)]

def Needed14_146 : Prop := Band 14 5443200000 840 115 1620000 needed14_146

def needed14_147 : List (ℕ × ℕ) := [(6882598,14347342)]

def Needed14_147 : Prop := Band 14 5443200000 840 355 1620000 needed14_147

def needed14_148 : List (ℕ × ℕ) := [(6999247,14456647)]

def Needed14_148 : Prop := Band 14 5443200000 840 232 1620000 needed14_148

def needed14_149 : List (ℕ × ℕ) := [(13324644,18833076)]

def Needed14_149 : Prop := Band 14 5443200000 840 2 1620000 needed14_149

def needed14_150 : List (ℕ × ℕ) := [(12464928,14610348)]

def Needed14_150 : Prop := Band 14 5443200000 840 111 1620000 needed14_150

def needed14_151 : List (ℕ × ℕ) := [(2962216,14578984)]

def Needed14_151 : Prop := Band 14 5443200000 840 106 1296000 needed14_151

def needed14_152 : List (ℕ × ℕ) := [(2429441,14138936)]

def Needed14_152 : Prop := Band 14 5443200000 840 202 1296000 needed14_152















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

-- Raster14R128
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL128 : Grid := ⟨13, 1214, (3, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 31, 34, 35, 39, 47, 53, 55, 59, 62, 63, 69, 79, 80, 83, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 223, 224, 242, 279, 383, 404, 419, 431, 639]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (13, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (10, [0, 1, 2, 3, 5, 7, 17, 39, 47, 55, 63, 69, 79, 125]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 24, 26, 27, 31, 34, 44, 49, 59, 69, 74, 79, 80, 134, 139, 143, 174, 224, 314]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 71, 74, 79, 80, 83, 89, 99, 104, 107, 111, 119, 125, 134, 139, 143, 161, 174, 179, 188, 209, 224, 287, 319, 323, 335, 349])], subDigits 0x32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 14688 0x32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8002600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffda00000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL128 : gridL128.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH128 : Grid := ⟨10, 1532, (10, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 320]), (6, [0, 7, 21, 28, 49, 63, 105, 133, 168, 217, 273, 343, 553]), (0, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (9, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 625, 715, 835, 1115, 1255, 1435]), (3, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119, 1399])], subDigits 0x503488140008081010842842010810802084104400c3a7400e0003458f0e4bb00315823340757ec40c652d67c951521c2175d769906564c8237975dbb02559c29195c31e9a41b3d23e38779578918d0ff9fa65ff7184deb7b7eb3ebf6775cfdfdcb1b6fe778f7bfdffcfff7dff3757fffeafdbcff7bdffff7fdff9fffbdfffbffffffe7fffffff5ffffbfdffffdd5fff7fffeff7dfbffbfffffdbfffefdfffe7ffffefffffffffffffffffffbfffff7ffffdffffdfdfff7ff7ffffffffffbffefffffffffffffffffffff7ffffffffff7ffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffdffffffffff8 12384 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000000000000000000000000000000020000000000000004000000000000040000000000000020000000000000000000000004002000000000020400400000000004000020404000000400008000080000000100804000080000000020000100510000001000800004400004a00000000000000080c800020000000800000520001800200000021000200020801000084a82800400010000020008041008000000052041000000000801041000008000c004240406001480000000120002024000a02a8000815c00446441300400001220800504200812940005064304308121162222906e24281a0423140c33094726457580937333d0413c990080ce6450c064440e0800280322c05002b907aa206b1154006d5b3813b78c06208d000ae054936d22266064519da09a38c28305a1404a02a22130c5d118791414117c021284b2912152016582a884b2c45108793020ce899d4110805ea9d8ec6eb07456b3906c2b1212d49d000a80c0370a6bc28c399961862cce186a82fd948b31b8afc5d4f6dd1bc87d7fe1cebeeffded5ff5dedeeef6e7e75f5bdb7fedeff78faefdd9e7d7deedd7effdd7eddfb6fffe6df9ffdf9e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH128 : gridH128.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R128
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need128 : Fin 14 → ℕ := ![143, 78848, 891, 1, 5, 27, 1, 1, 189, 5120, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base128 : Fin 14 → ℕ := ![143, 78848, 28512, 1, 4320, 864, 1, 1, 6048, 138240, 1, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels128 : Panels := ⟨1, 864, 2647296, [], subDigits 0x8 17812 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8002600000000000000000000000000000000000000000000000000000, [3064, 3065, 3066, 3067, 3068, 3069, 3070, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080]), (0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffd9ffffffffffffffffffffffffffffffffffffffffffffffffcdfff, [3065, 3066, 3067, 3068, 3069, 3070, 3071, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080]), (0x32000, [3065, 3066, 3067, 3068, 3069, 3070, 3071, 3073, 3075, 3076, 3077, 3078, 3079, 3080, 3082])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs128 :
    Inputs 5443200000 840 391 1620000 1879581 0 2 need128 base128 gridL128 gridH128 panels128 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows128 : panels128.ok gridL128.out gridH128.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected128 : Needed14_128 :=
  bands doneL128 doneH128 inputs128 rows128
    (xs := needed14_128) (by decide +kernel)

end SunCheck14
end

-- Raster14R129
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL129 : Grid := ⟨7, 1216, (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 18, 19, 22, 23, 25, 26, 28, 30, 33, 34, 38, 40, 43, 46, 48, 52, 54, 58, 61, 62, 68, 70, 73, 78, 79, 88, 94, 98, 103, 106, 110, 118, 124, 126, 133, 138, 142, 148, 158, 160, 166, 173, 178, 187, 190, 198, 208, 214, 222, 223, 238, 250, 254, 268, 278, 286, 298, 313, 318, 322, 334, 348, 376, 382, 398, 418, 430, 448, 523, 558, 628, 638, 646, 698, 798, 808]), [(0, [0, 33, 297, 374, 429, 451, 517, 539, 583, 605, 649, 682, 693, 759, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 223, 242, 314, 323, 404, 566]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 59, 63, 69, 71, 74, 79, 89, 95, 99, 104, 107, 111, 119, 125, 127, 139, 143, 149, 167, 174, 188, 191, 199, 209, 215, 223, 224, 239, 255, 269, 279, 299, 335, 349, 359, 383, 399, 479, 511])], addDigits 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 6104 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000100000000000000000000000000000000000000000000000000000000000100100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000004000004004000100000004000000000000000000000000100000000000104000000100000000000000010010000000000000000000000004000100000104101000000100000000000000000000000100004100000824100000100000000000000000000020004100000004104044104124000100000104024004004024024014004004000004000004004000004030024020000020110114000000000004000000001004040900800004801800925421108224500940830321029d101401004608241050040000201010000050000200203fbefffffffbefbfbbefbedbeffefffffefbfdbffbffbfdbfdbfebffbffbefbffbfffffbefbeffffbecffdbfdfffffdfeefeebfffffffffffbffffffffeffbfbf6ff7ffefb6fe7ff6daadeef7ddbaff6bf7cfcdefd62efebbeffb9f7dbefaffbefffdfefefffffaffffdffdfc00100000004100044100120000000000100024004004024024014004004104004000004100100004130024020000020100104000000000004000000001000040800800000800800925521108224500940830321029c10044000460000005004100020101000005000020000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL129 : gridL129.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH129 : Grid := ⟨11, 1594, (11, [0, 22, 33, 44, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 814, 869]), [(0, [0, 99, 297, 396, 594]), (6, [0, 96, 144, 576, 816]), (4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (3, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 711]), (10, [0, 33, 44, 143, 154, 165, 220, 264, 297, 374, 429, 517, 539, 605, 649, 759, 814]), (2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 203, 245, 273, 308, 329, 413, 497, 553, 693])], addDigits 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78 9728 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH129 : gridH129.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R129
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need129 : Fin 14 → ℕ := ![3575, 2673, 11, 7, 243, 25, 1, 20736, 1, 1, 42525, 11, 11, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base129 : Fin 14 → ℕ := ![3575, 85536, 11, 6048, 7776, 21600, 2, 20736, 1, 1, 42525, 9504, 9504, 34749]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels129 : Panels := ⟨1, 864, 1379654, [], addDigits 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 11332 0x0, [(0x4000000104001104004800000000004000900100100900900500100100000100000100000000100c00900800000804004100000000000100000000040001020020000020020024950844208914025020c0c840a7040100001180000014010000080404000014000080000, [1597, 1599]), (0x400000000000400000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000010000000000000000400000000000000000000000, [1597, 1600]), (0x10000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1597, 1601]), (0xfefbffffffefbefeefbefb6fbffbfffffbeff6ffeffeff6ff6ffaffeffefbeffefffffefbefbfffefb3ff6ff7fffff7fbbfbafffffffffffefffffffffbfefefdbfdfffbedbf9ffdb6ab7bbdf76ebfdafdf3f37bf58bbfaefbfee7df6fbebfefbfff7fbfbffffebffff7ff7f, [1598]), (0x10000000000010000010010000400000010000000000000000000000000000000000000010000000000000000000000040040000000000000000000000010000400000010004000000000000000000000000000000400000400002090400000000000000000000000000080, [1599, 1600]), (0x400000000000000000000000000000000000000000, [1599, 1602]), (0x400400000000000000000000000000000000000000000000000000000000000000000000000000000, [1600, 1601]), (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1603, 1604])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs129 :
    Inputs 5443200000 840 305 1620000 1483560 2 1 need129 base129 gridL129 gridH129 panels129 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows129 : panels129.ok gridL129.out gridH129.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected129 : Needed14_129 :=
  bands doneL129 doneH129 inputs129 rows129
    (xs := needed14_129) (by decide +kernel)

end SunCheck14
end

-- Raster14R130
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL130 : Grid := ⟨9, 1340, (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 159, 161, 167, 188, 209, 223, 251, 255, 269, 279, 314, 319, 323, 335, 359, 377, 383, 419, 431, 447, 479, 485, 511, 539, 559, 575, 629, 639, 647, 719, 755, 767, 809, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295]), [(9, [0, 275, 550, 825]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 55, 62, 69, 74, 80, 95, 104, 107, 125, 127, 134, 161, 174, 188, 223, 224, 242, 314, 404, 485, 524, 566, 599, 629, 674, 699, 895, 944, 971, 1049, 1133, 1214, 1259, 1279, 1295]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 49, 53, 55, 62, 63, 69, 74, 80, 83, 99, 104, 111, 127, 134, 139, 143, 159, 174, 179, 188, 199, 209, 215, 223, 224, 242, 255, 279, 314, 319, 335, 349, 359, 399, 404, 447, 449, 479, 485, 503, 511, 674, 699]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 80, 95, 99, 107, 111, 119, 127, 134, 139, 143, 149, 161, 167, 174, 179, 191, 199, 209, 223, 224, 255, 287, 299, 314, 319, 323, 335, 349, 359, 383, 399, 404, 447, 449, 479, 503, 524, 559, 575, 599, 629, 639, 671, 699, 799, 863, 1079, 1119, 1133, 1295])], subDigits 0x5ffc000018fffbffe80000000019bffffffffffffaffbffffbfffbfbebf80000f9bbbbbbbabbaaaaabaebaeaea2a622c940000001004000004000100040000040001001001101004004040040001144000040000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffffffefffffffffffffffffffffffeffffffffffffffbefbfffffbfffebffffffeffbfffffffffffffffffffbfffeffefffefefffffbffffbffffffffffffffff000041000104100000100000004000104040000004044000040040000040045004004040004040004040144444444454455555555555555d5ddd78 7604 0x40000000000000000000000000400400000000000000000000000400000000000000001000000400000040000000000000000040000000400000000000000010000040000400000010440000400000000000000000000000000000000000000000000000400000041440000000000010040000010000000000000010000000000000041040000040001400000010040000000001000000000400010010011010000040000400001400000000000000000000010000001005ffc000018fffbffe80000000019bffbfffffffffaffbffbfbfffbfbebf80000f9bbbbbbbabbaaaaabaaaaaaea2a222c800000000000000004000000000000000000000000000004000040000001004000040000fffffffffffffffffffffffffffffffffffffffffffbffffffbefffffffffffffefffffffffffffffffffffffeffffffffffffffbefbfffffbfffebffffffeffbfffffffffffffffffffbfffeffeffeefefffffbffffbfffffbffffffffff000041000104100000100000004000104040000004004000040040000040045004004040004040004040144444444454455555555555555d5ddd7800000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL130 : gridL130.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH130 : Grid := ⟨13, 1593, (9, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 359, 383]), [(0, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (13, [0, 143, 286, 429, 572, 715, 1001, 1144, 1287]), (11, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023]), (8, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 399]), (5, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399]), (1, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1397, 1573])], subDigits 0x904940105900904101504589945180c055449541401005155951d9d551d5435bc198c9dfd9f95593c995dbc95d95d95dd9539345d15b55cd9555d9dd5545dc4bd16417550f17d751f5c7741915d7d9f14d9dfd51f555d5df557d1ff5dd55b9d555d9d7ddfd5d5d7f77d5ddd5fd55ddf5dfddffff7fd7d5df7fdd7fdf55fdfdddfdd75fd7dddddfdfddf5d3d9d5fddddff5ddddfdff5fdff7775dfdffdffdfdddfffddfdfdfdd5ddffffffff7d5fddfddd7fddf77ddfdf77f5fff7f5ff7ffffffffffffdf7ffffffff7ffdfffd7fffffffffffffffedf7fdffffffffffff7ff7ffffffffffffdffffffffbfffffffffffffffffffffffbdffffffffffff7ffffffffffffffffffdfffffffdfffffffffffffffffdfffffffffffffffffffffffff7fffffffffffffdfffffffff7fffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 16584 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000800400000000004000000000000000004000000000044000000000000000000000000000000000000004000000108000000100400000400800000400040010004000100444010000005210000100000000000010000010000000000020042002044040104040404050400100002211044000404004404000000000100441001250020001800a01800081200210800103013241800001400345649110605f6054c551805045311571700de040c04884616140010020048055a3d4bddf6c40777f9f3e057bf74e6d555c00d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH130 : gridH130.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R130
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need130 : Fin 14 → ℕ := ![143, 11, 155925, 1, 1, 27, 1, 6400, 27, 7, 1, 891, 275, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base130 : Fin 14 → ℕ := ![108108, 8316, 155925, 1, 1, 756, 1, 6400, 756, 756, 1, 24948, 275, 108108]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels130 : Panels := ⟨1, 756, 4020, [], subDigits 0x4 19960 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4100000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 19]), (0xffffbefffefaefffffeffa003fbffe600000017ffbfbbffe600000000000000000000000000001403fbfe02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]), (0x5ffc000018fbfbffe80000000019bbebbffffbffbaffaffbfbfffafbebf80000b9bbabbbbabbaaaaaaaaaaaaaa2a2228800000000000000000000000000000000000000000000000000000000000000000000000, [5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]), (0x4000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [5, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]), (0x4104000004000140000001004000000000000000000040001001000101000004000040000000000000000, [6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]), (0x1000000000000000000040000000000, [6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x41000104100000000000004000100040000004004000040000000000005004000040004040004040104444444454455555451451515d59dd36bffffffeffbfffffbfffefffbfffffbfffeffeffeefeffbffbfbffbfffeebbffffbffff, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x40000000000000000000000000000000000000000000000, [7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x40000000000000004000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (0x4000000000000000000000000040040000000000000000000000040000000000000000100000040000004000000000000000004000000000000000000000000000004000040000001004000040000, [8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs130 :
    Inputs 5443200000 840 313 1620000 2064753 3 0 need130 base130 gridL130 gridH130 panels130 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows130 : panels130.ok gridL130.out gridH130.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected130 : Needed14_130 :=
  bands doneL130 doneH130 inputs130 rows130
    (xs := needed14_130) (by decide +kernel)

end SunCheck14
end

-- Raster14R131
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL131 : Grid := ⟨10, 976, (0, [0, 1, 3, 6, 9, 11, 13, 15, 17, 19, 24, 26, 27, 34, 47, 49, 69, 79, 80, 95, 104, 127, 159, 161, 167, 174, 199, 223, 224, 242, 255, 279, 287, 299, 314, 319, 349, 359, 377, 383, 404, 431, 447, 449, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895]), [(10, [0, 143, 286, 429, 572, 715, 858]), (7, [0, 1, 2, 3, 4, 6, 8, 9, 13, 14, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 53, 55, 62, 63, 69, 74, 80, 83, 89, 104, 111, 125, 127, 134, 143, 149, 159, 174, 188]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 47, 49, 53, 55, 62, 63, 74, 79, 80, 95, 99, 107, 111, 125, 127, 134, 143, 149, 159, 167, 174, 179, 188, 191, 199, 209, 223, 224, 251, 255, 279, 287, 323, 349, 383, 399, 404, 419, 447]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 39, 41, 44, 47, 49, 53, 62, 63, 69, 71, 74, 79, 80, 89, 95, 104, 107, 111, 125, 127, 134, 139, 143, 149, 161, 167, 174, 188, 199, 209, 215, 224, 239, 255, 269, 314, 335, 359, 399, 404, 524, 674])], subDigits 0x800000020000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffdffffffffffffffffffffffffffff7ffffffff7dffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffff7ff7fffffffffffffffffffffff7ffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffff7fffdfffffffffffff7fffffffffff000000000800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800820000020000000800000000001 4848 0x800000020000000000000000000000000000800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800020000000000000800000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL131 : gridL131.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH131 : Grid := ⟨11, 1569, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 374, 429, 517, 605, 649, 682, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(7, [0, 128, 192]), (8, [0, 35, 70, 105, 175, 245, 280]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122, 1287]), (3, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 625]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 121, 209, 264, 297, 374, 385, 451, 517, 539, 649, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375])], subDigits 0x60508c85420125105a67138bb3d84d37afe1b96256fcc37b57283da1b482b1d4765bcdf1e9fbe38f71fff57363f7c5e974a7bddee7ffff7fdf6ffffeffbfffffdf5fef6fcbfdfffeffffdffffefffffffffffffffffffffffffffffffffffffffffffffffff7fffff 15688 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000000200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000840000000200000008000200000000000000000000001000000000000000000000000004000200000040000020000000000200000020000000400000000500080000000000a00004000040002040000080420200800801000005010000000000000000080010200002084000004548048210a0b000005000022a3840d0b0a802005210004100d53808a01008061800282848828908210110000083b90a96592010111cd3059ca27780920112100841a908202978b7b80138000c0238443319254708c4908e636ac7052ada5225c06a2b56a1fd366bb1d67d5c721acc1d0d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH131 : gridH131.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R131
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need131 : Fin 14 → ℕ := ![146432, 11, 6237, 1, 5, 27, 1, 1, 27648, 35, 1, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base131 : Fin 14 → ℕ := ![146432, 9504, 6237, 1, 4320, 864, 1, 1, 27648, 30240, 1, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels131 : Panels := ⟨1, 864, 1358544, [], subDigits 0x2 18104 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffff7ffffffff7dffffffffffffffffffffffffffffffffff7ffffffffffffffff7ffffffffffffffffffffffff7ff7fffffffffffffffffffffff7ffffffffffffffffffff7ff7ffffffffffffffffffffffffffffffffffffff7ff7dfffffdfffffff7fffffffffff, [1573, 1574, 1575, 1576, 1577, 1579, 1580, 1581, 1582]), (0x800000020000000000000000000, [1573, 1575, 1576, 1577, 1578, 1579, 1581, 1582, 1583]), (0x800000000820000000000000000000000000000000000800000000000000008000000000000000000000000800800000000000000000000000800000000000000000000800800000000000000000000000000000000000000800020000000000000800000000000, [1574, 1575, 1576, 1577, 1578, 1580, 1581, 1582])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs131 :
    Inputs 5443200000 840 376 1620000 966487 3 1 need131 base131 gridL131 gridH131 panels131 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows131 : panels131.ok gridL131.out gridH131.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected131 : Needed14_131 :=
  bands doneL131 doneH131 inputs131 rows131
    (xs := needed14_131) (by decide +kernel)

end SunCheck14
end

-- Raster14R134
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL134 : Grid := ⟨11, 1089, (3, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 31, 34, 35, 39, 44, 47, 49, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 127, 134, 139, 159, 167, 174, 179, 188, 191, 224, 239, 269, 279, 299, 314, 319, 323, 359, 383, 399, 404, 419, 431, 479, 511, 524, 539, 566, 629, 647, 671, 699, 719]), [(0, [0, 143, 286, 429, 572, 715, 858]), (5, [0, 2, 3, 4, 7, 13, 22, 23, 25]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297]), (11, [0, 11, 22, 33, 55, 209, 308, 363, 418, 440, 473, 506, 572, 638, 671, 682, 748, 770, 803, 858, 869, 902, 968]), (8, [0, 1, 3, 5, 7, 8, 9, 11, 14, 15, 17, 26, 27, 29, 31, 34, 39, 47, 49, 53, 62, 63, 74, 79, 89, 95, 104, 107, 125, 127, 134, 139, 143, 149, 159, 167, 191, 209, 215, 223, 251, 255, 269, 279, 377])], subDigits 0x4 11104 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL134 : gridL134.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH134 : Grid := ⟨11, 1392, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 209, 264, 297, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221]), [(6, [0, 96, 144, 576]), (0, [0, 99, 297, 594, 693, 891]), (3, [0, 45, 135, 270, 315, 585, 675]), (5, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 133, 161, 168, 203, 273, 343, 413]), (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 216, 243, 306, 351, 441, 495, 711, 891, 999, 1251]), (8, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 85, 100, 115, 135, 155, 175, 205, 235, 275, 310, 355, 415, 475, 555, 715])], addDigits 0x8040201208009009048049209041249248248200008201208208208249208208048241208208208049241209008048201241209008209208201248249209248049241249049248249249249208208209249008209249209209201248249209249248209241248248049249241249249209208241249249248249049248249249209249249209249048249249249249249248209249049249249249241249249049249209249249249249249249249241249249249248249248249248249249249249249249249249249249249249248209249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249049249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249241249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249241249249249249249249249249241249249249241249249249049249249049249249249249249241249249249249049249249241241249249049249249249241249249249249249241209249049241241249049249241249049249249249040249249249241249241249049049249241009248249249249249249248249249049249249249249249241049041040049249249049241249209209048240249249249249241049249048241249009 2280 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH134 : gridH134.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R134
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need134 : Fin 14 → ℕ := ![143, 2673, 11, 1, 1215, 1, 7, 20736, 1, 5, 243, 11, 11, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base134 : Fin 14 → ℕ := ![143, 85536, 11, 1, 38880, 2, 6048, 20736, 1, 4320, 7776, 22, 9504, 243243]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels134 : Panels := ⟨1, 864, 1202814, [], subDigits 0xffffffffffffffffffffffffffffffffffffffffc1 15496 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs134 :
    Inputs 5443200000 840 281 1620000 3815502 0 1 need134 base134 gridL134 gridH134 panels134 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows134 : panels134.ok gridL134.out gridH134.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected134 : Needed14_134 :=
  bands doneL134 doneH134 inputs134 rows134
    (xs := needed14_134) (by decide +kernel)

end SunCheck14
end

-- Raster14R135
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL135 : Grid := ⟨10, 1478, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 223, 239, 255, 269, 279, 287, 299, 314, 319, 335, 359, 377, 399, 404, 419, 431, 447, 449, 479, 511, 524, 539, 629, 639, 671, 674, 699, 719, 767, 809, 1079]), [(10, [0, 59, 895, 1007, 1259, 1295, 1399]), (0, [0, 143, 286, 429, 572, 858, 1144, 1287]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 385, 429, 451, 539]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17, 19, 20, 24, 27, 31, 34, 39, 62, 63, 71, 104, 107, 125, 134, 159, 161, 174, 188, 269, 279, 314, 944, 1133, 1259, 1279]), (7, [0, 1, 2, 3, 4, 5, 7, 8, 14, 15, 17, 19, 24, 26, 29, 34, 35, 39, 53, 55, 59, 63, 69, 74, 79, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 167, 188, 191, 199, 215, 223, 251, 255, 279, 287, 299, 319, 323, 335, 349, 359, 399, 431, 447, 449, 479, 503, 524, 639, 647, 671, 674, 767, 799, 809, 895, 899, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1259, 1279])], subDigits 0x1 14364 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL135 : gridL135.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH135 : Grid := ⟨10, 1603, (10, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 264, 319, 341, 385, 429, 484, 517, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397]), [(3, [0, 1024]), (0, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (9, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (2, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275, 1435]), (7, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955, 1275, 1435]), (6, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255, 319, 399, 639, 799, 1279])], addDigits 0x108400180010042000464284a12100101084021a1206002110400181401c407100629002000c03108500480610000540521080c10208c245890c5380e18061601250b880091265802509024618456900450d8428b006c86620c155160718d01dc5610c66f2e9340d5b4d5517cdb6512237c17754a6e994c248c119ade3e2f70755c45847659844328db579fa57ec8e7fce57d5751bf87791ea6d52cfc5777fcf52d57dd7417df4b1f95741f4f1446610f43d7d577dd471ad1351d575ddf55fdc75de5955b5737fd6f3e5addd7f54dc3de07115c65567515be5f3fbd555cea53dd377b6e73d7b7fffdd5b7dc1e535dc4d75ea73e9675ff477cf47fdd7dd3fdbd5de79e976fddcd7f953f6fd7d3dd77ddc5b7cd6fda4fd5d7f57ee7ffddfddd75f2cffdbff9dfd65b6f577db4bfdfd9f7ddf99d4fa6d4df7d7f7feff85df395dd757d4f75fcb7f9575fffb5dff7bfd7d787dffedf7d2d737dfd37df7ffab1fdbedf77dfbfbcbf9bfdff4d7f77f76fbdd15dd7df3dc77aeff5dfd793d5b5dcdfdffc737d77d7ddbd5e7f77ddf76fef17bf7d5ff3ddd5f7fdcfbfd5fd7ff77fffbffdff71fdbdcf7e7edffffdd77dd7fbaddfdffcffdd77ffcf7dff6ff7f7f7fedf395fb5fdffbecf6ffdfb7bdecfbf775bccb7ddd7f7d975ffe777fdf3dcffffcbff5dc7beff7ddf5f5fff777d7f59ffb7fda53fd7f7dfdb5fdf7b9fdf7bddf79d4b72d9fdbfdb5d9f7f9d7759ffb1df7f37dff7bedbadd5ddfd7ddbefb7dd77f3d7b5bd79cdbdb1bcf757dfb9df6dc2ddffdedfa7d7df9dbf5fd9f7e9e3bbdf6ddffd7fdff7ddffb3fdbd7fed9bd9b57cfb1fd7f77fd7dffeff5fcdb6df7ffcdf9dd7f5fd6be9fdf5fe6df7dfaddfdfafdcdf3f5fd1f99bff5fb6dfed7cddfff7f95c77d3fdf3f8ddb7fbfd5deff7bdaffd5f5ff9b5fb5b9ffffd7ddf57f5fdfd3e7ffff7f97fd7dbedbb5b7ffddffddfdbf9b1df6762f7ffbddf49d54f7f5dfbffb4f9ddfef1f5bc4f79d5ebbdff35f5be5f5ff6fffd3ffd77dcabbb7afffdbdcbef97f1bfbf7f5fd7fb7ffe7bffbcdd6d9edbebbdff5bffe37f9fdffdbbdd5dbbddfcdf7b9dd7f93d6ba9f4f4bfdffefbb54fffeff0dd353f59f5b7df7b9fd33f3d5fd7d4bfaf7bd97ff1ddfffbcbbdbddf77fdb33d5fdf7dbb7df99dc7f69fdb955dfd5ddebf7ef3bfffb3ffd59fd93df71ffd559cbdfa5d6f37ddffecdf1dd7fd6d97f8fff6bf15fef79dbe5b5abda9f9ff977dbd7f5ff25f773dfdbff7bfbfff7ddefeff9fb7df3f777b67bdfb7feff7ffffff7ddafff97dfffdfdfbbfdffffff9fdffbffdafffdbffdfff5ff7bffffffd7ffffffffffddff7fffffdff37ffffbfd7dfffffedffddd57d7fffbdfb7ddffefdfdfdfff7dfffddd77ffdffffffff7dff7fdfffdfffffffdffff7ffeffef7fdffdfffdfdffdfffffffbff7ffffdf7ffff7fffdfffdf7ffffffffffffffffffffff7fffffffffffffffdfbfffdfffffffffdffff5fffffffdfffffffffffffffffffff5fffd7ffffdfffffffff7fdfffffffdfdffffffff7fdefffffffffffffffffffd7fdffdffdf7ffff7fffffffffff77ffff7ffbdffffffff7dffff7ff7ffef7fff7fff7fdffffffbfbffdcf6bf7dfff7fbffffffffffffffdffffffb7d7fffffdb77dff7ff7fffffffffbfffffdffffffffffff7fffbfffdffdefd7ffbfffffffdf6feffffff77ffffeffffffffcfffdeffbfbffbf7ff7ffffffdd57fedbfefff7fcffbfd7bfffffffeee7ffbfffdff7fff7fffffdf3ff7bdfffff7ffffefffdffffddb7ffcffde7ffdffffdaff7bfa7ff7ffffb6ffffff9fdf57ffffffdffdffffdffffbefffbffdfffddf759fdfbffbeffd7ff9bfbfbffffdddffedfbaddf5fdef6bdffffdfefbdff1fbedbbfff7fafdbfd65ba95fbff6f9dddfddddbff46f23ffebbc7b7dc5fcfbe91bc9f7fc7f58dffbfcdfebedd57dbdafe1bffe7f25d979bd767fbd399f465feec7bf7fe3c6fdaed7da9bc3e95cf5d5ed78cb1bfafa7dfbdb64b45c3dd4f9231cbb99e7c3fc5c51ef982c6981f3a39e41549dc53db4b1742ab9a912c6b67cfbb99efbfd4fc7fa5659cf3b5d94af9c878ac3ef126f61b8cb1199df40a0ed0d9040a30bcb2092b729045a1997a38482c94d58ab8a000ce5429020340b091018242d8b0290d40e0a80c1a0088034e024708001c0c169082100b0a0004298e2a3408415e403080a810a4316dc60918a3d44d10d22207a50d581ba74b6f64aa5a7bfd5df1e9290cec95efcd7f4b3d5e2e0b154f773f3da394adcbb7cfd06ec9afd1b57d7e6fd9d4697a2fd1bc9edbb4c4cb291a936da47d69aefab4ad590c439a8d1c1ef512de0f1d9aad248b0b029020058b40845b209452a0a45a48105a2c2c0b848226290a1139845c0800ca3400104590020c004008240888151246210a910100050c8008602b0864a00008d000c05e080028212400080090010603408080610040809 1468 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH135 : gridH135.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R135
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need135 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 193536, 1, 1, 27, 5, 1, 891, 77, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base135 : Fin 14 → ℕ := ![143, 11, 24948, 1, 3780, 193536, 1, 1, 756, 3780, 1, 24948, 8316, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels135 : Panels := ⟨1, 756, 2423736, [], subDigits 0x2 18776 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs135 :
    Inputs 5443200000 840 331 1620000 3350637 0 2 need135 base135 gridL135 gridH135 panels135 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows135 : panels135.ok gridL135.out gridH135.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected135 : Needed14_135 :=
  bands doneL135 doneH135 inputs135 rows135
    (xs := needed14_135) (by decide +kernel)

end SunCheck14
end

-- Raster14R136
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL136 : Grid := ⟨9, 1263, (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 111, 119, 125, 127, 134, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 566, 599, 639, 671, 674, 699, 767, 799, 1007, 1133, 1151]), [(0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 286, 297, 319, 341, 374, 484, 517, 583, 605, 682, 759, 869]), (9, [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 15, 17, 19, 34, 62, 69, 79, 239, 242, 335, 377, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 251, 255, 269, 279, 287, 299, 314, 319, 349, 359, 377, 383, 399, 404, 431, 447, 449, 479, 524, 539, 575, 629, 639, 671, 699, 719, 944])], subDigits 0xd757ffdf7df7ff5d97ffd5dfff5f77d5d5fd3f5f75b77d75d7ffbe9f7fe7de7fbff75176f7f5f7ffd5f7fffff7fffdffbf79fdfe7d5d5f7ffff7ffffdf7dbfffffffff77fffe7ffff779fff7fffffffdfff7fffffafffffffffff7fffffffffffefffff7f7ffffffffffffff28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088600080000000200080000050000000000080000000000010000080800000000000000ffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28a88020820800a268002a2000a0882a2a02c0a08a48828a28004160801821804008ae89080a08002a080000080002004086020182a2a080000800002082400000000088000180000886000800000002000800000500000000000800000000000100000808000000000000000000800002000000000000000000000000000000000800000000004000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000a7f7fffffafffffffffff7fffffffffffefffff7f8 6104 0x28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088e000800000002a8000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL136 : gridL136.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH136 : Grid := ⟨9, 1249, (9, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089]), [(5, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (7, [0, 32, 64, 96, 128, 224, 320, 384, 544, 704, 992, 1184]), (0, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 375, 425, 500, 575, 675, 875, 1025]), (1, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 497, 553, 623, 665, 833, 1001, 1113]), (2, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399, 559, 699, 799, 1119])], addDigits 0x2605c309100b209a619041e0521e3d0072e41d37a109cdd3062e852016e789d8ae98e9f15c971f813d3ce068a2f2c3dfdf860f58f52b90d1695f694778d62af2f4eb5e4db6996f1848335ab3ddb01caed99fedd7ebab77366788fd1ef9d9ed5eedcb3c74dd53defffccebbe1efff6ed53eb8ebffdade957bbeabeffe6fdebbffff8ffddee7aebdfffbbff9ef3ff1ffefdf7fff7edff3dffbffbf7ade1bffffefd9feffffdfadfefdbefafffffffffebffffb7bff9fdfbefef7fbeffddd7bdfffffffff7fffffd7bdff5fbfff7fbdefb7efdf6fffbffeffbf7dfbffffbffefffffffeff3ffff7febfb7fffffffb3fefffffffffdeffbfffffeefffeffffffffffbffffffffdfbfefbfffffffffffffffffffeefffffefffbf7ffffdfffffffffffef3ffeffefffffffffffdfffffffffdeffffefbffffffffffff7effffffffffffffbffffffffffffeffffffffffff7ffffeeeffffffffffffffffffffff7ffffffffffffffbfffffffffffffffefffffffffffeffffffffeffffffffffffffffffffffffffffeffffffffffffffbfbfffffffffefffffffffffffffdffffffffffbfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefbffffffefffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffefffffffffffffffffffffffffffbffeffffffffffffeffffbfffffffffffffffffffffffeffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffffbfffffffffffefffffffffffffffbfffffffffffffffbfffffffffffffffffffffffffffffffffbfeffffffffefffffffffffffffffffffffffafffeffffffbffefffffffffffffffbfffffffbf6fbffeffefffbfbf7fffbfeffbfffffffffffbffffffffffffffffffffefffffffffdffffffffbffffbbff7fffffffebbfafffebfbffbffffffeffffffbebfefbffb7fffbfffffffbfffffffbfffbfffeffefbeeffefffbffbbbffbeffbffbfefffaaffbffbff3eeffebfbffbff73fffffbfeff6fbffeffbebeeffbb7bff9f3fffffffbfff7feeff6efbffffaebbfeefb7b7dbdebfbf77bbeffffefa7efaffe3ffbebbfaffffebffffbafeffbffbebefaebffffbfbfba2ebebabf6fefffffb3fbff6afa6b7babaffbe6be39d73baffbfb9ffff5eb6fafbaabab3fefef7f1e38b63aebbf4eba7d3bbbbee7af2ebfb3eabbf333fd7f3a28e6e9baffab7e5832e319b7bbb2a26ae2aaf223b9aabaffcbaa6aa6fb3b2e320b1aa9ad786aace33ebf32aaa387a889355f7ae4404f30b7cab786b9adae682aaa8a3e6aa6daa5879a83044818e1ea5c4c8288a08a32a1aa4a88 940 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH136 : gridH136.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R136
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need136 : Fin 14 → ℕ := ![143, 11, 456192, 25, 7, 27, 1, 1, 675, 1, 512, 6237, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base136 : Fin 14 → ℕ := ![143, 11, 456192, 21600, 6048, 864, 1, 1, 21600, 1, 13824, 6237, 9504, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels136 : Panels := ⟨1, 864, 3237408, [], subDigits 0x2 13840 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000080000000000400000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3758]), (0xd7577fdf7df7ff5d97ffd5dfff5f77d5d5fd3f5f75b77d75d7ffbe9f7fe7de7fbff75176f7f5f7ffd5f7fffff7fffdffbf79fdfe7d5d5f7ffff7ffffdf7dbfffffffff77fffe7ffff771fff7fffffffd58000000000000000000000000000000000000000000000000000000, [3747, 3748, 3749, 3750, 3751, 3752, 3753, 3756, 3758]), (0x8000000000000a7f7fffffafffffffffff7fffffffffffefffff7f7ffffffffffffff, [3748, 3749, 3750, 3751, 3752, 3753, 3754, 3756, 3758]), (0x28a80020800800a268002a2000a0882a2a02c0a08a40828a28004120801821804000ae89080a08002a080000080002004086020182a2a08000080000208240000000008800018000088600080000000200080000050000000000080000000000010000080800000000000000, [3748, 3749, 3750, 3751, 3752, 3753, 3755, 3756, 3757])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs136 :
    Inputs 5443200000 840 262 1620000 1545899 0 3 need136 base136 gridL136 gridH136 panels136 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows136 : panels136.ok gridL136.out gridH136.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected136 : Needed14_136 :=
  bands doneL136 doneH136 inputs136 rows136
    (xs := needed14_136) (by decide +kernel)

end SunCheck14
end

-- Raster14R137
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL137 : Grid := ⟨10, 908, (0, [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 19, 26, 27, 39, 41, 44, 47, 49, 53, 59, 62, 69, 71, 74, 79, 80, 95, 104, 111, 125, 134, 139, 159, 161, 167, 174, 188, 191, 215, 223, 224, 242, 251, 255, 269, 279, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899]), [(10, [0, 143, 286, 429, 572, 715, 858]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 19, 20, 23, 27, 31, 34, 35, 39, 41, 55, 63, 69, 79, 83, 104, 111, 127, 139, 159, 223, 255, 279, 319, 335, 419, 447, 511, 559, 566, 639, 895]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 29, 31, 34, 35, 47, 55, 62, 63, 69, 71, 74, 80, 83, 104, 107, 127, 134, 149, 161, 167, 174, 188, 199, 223, 224, 255, 287, 299, 314, 319, 323, 377, 447, 449]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 23, 26, 27, 29, 31, 34, 35, 39, 44, 47, 53, 59, 62, 69, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 167, 179, 188, 191, 223, 242, 335, 377, 383, 404, 419, 447])], subDigits 0xbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000000000000000000000000000000000000000000000000000000005f2fffc0059fffffffefe8 8216 0xbfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea0000000000000000000000000000000000000000000000000000000000000000000005f2f7fc0059ffffdf7ef67ffffffffffffffffffffffffffffffffffff7fdffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffff7ffdffffffff7ffffffffffffffffffffffffffff7fdf7ffffffffffffff7fffffddf5ff7ffdfffa0d0003ffa600000001018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f2f7fc0059ffffdf7ef67ffffffffffffffffffffffffffffffffffffffdfffffffffffff4020000000000000000000000000000000000000000000000000000000000000000000015ffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200a00800000000008000000000020800800000000000000000000000000000000000008020000000000000bfdfffffffdfffffdf7fffffffffff5dffffffffffffffffffffffea0000000800200000000800000000000000000000000000008020800000000000000800000020000000200000000200000000008000000000000800000000000800828000200000808000000000000800000000000020000020800000020000a200000000000000000000001600⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL137 : gridL137.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH137 : Grid := ⟨11, 1214, (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979, 1045, 1089]), [(4, [0, 25, 75, 150, 175, 325, 375, 675, 775]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1122]), (6, [0, 7, 14, 21, 28, 35, 49, 63, 77, 98, 133, 161, 168, 203, 273, 343, 413, 518, 693, 833]), (7, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 24, 27, 31, 34, 39, 49, 55, 69, 79, 99, 111, 139, 159, 174, 199, 223, 279, 349, 399]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 759, 781, 814, 869, 913, 979])], subDigits 0x14f1149513073658147c39046f1455d550dd5b4fd3cf4534f1fff5b35fbff37d657fe7b7a55ff4d7d39c7f0f8ffdffb5dffd9fdf8fffdf7ffdff7ff4dff7bbf13f7fbbeda8f7fffe77fdf7ff69fdddfdb7fef7fffbfef5f7f777fff7f7f3dff7ff7f7fffffffff5fffffdfffff6f7dff7ff7fffff7fbfd7e7ffdfdffffb7ffffffdffffffffffffff7ffdfdff7ffffffffffbfdfffffff7fffdf5dffffff7fffffffffffffffffffbfffffffffffffffffffffffffffffdffffffffff5ffffffdffff7ffffffffff3fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff8 9100 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000400000000080000000000000000000000000800000000000000000000000000000000000000020400002000000008000000800000000000000022000000008000000000000000000400000020000400000002002800000001000020000000802000000080000000026000000000000000100000000800008000000000000000001000000120010102000000000000001000000080002121000000000000100040000a200020200044000000000040001000200818c31000900200000008000002102000002010000020080200000260000400020000141c0020020a00004100000218800080004010000200000000000108000a000d000080008000f20000002080000382104000ce020000620100401300b0818803440009024c000000024200850400022880440011100108389c9060ad4a080e02000a01249cc148c8b410c4e0022505a5a09200900d535140900820ab3324a1f220802b990a11898d48080258d93803347408019a8c4006ba6e210615200409df318356cecfa332477945bbcb1890e56c6cccb6902555556c1324e23c2a143f0ec910aedec55a07f7740f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH137 : gridH137.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R137
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need137 : Fin 14 → ℕ := ![25025, 11, 456192, 1, 1, 675, 1, 7, 27, 1, 12800, 891, 11, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base137 : Fin 14 → ℕ := ![25025, 9504, 456192, 1, 1, 21600, 1, 6048, 864, 1, 12800, 28512, 9504, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels137 : Panels := ⟨1, 864, 1051620, [], subDigits 0x4 13788 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffff7fdf7ffffffffffffff7fffffddf5ff7ffdfffa0d0003ffa60000000101800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1218, 1219, 1220, 1222, 1223, 1224, 1225]), (0x5f2f7dc0059ffffd77ef67fffffff7fffffffffff7ff7d7fffdfffff7f7fdffffffffff7ff4020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1218, 1219, 1221, 1223, 1224, 1225, 1226]), (0x200a008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1222, 1223, 1224, 1225]), (0x80000000000208008000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226]), (0xbfdfffffffdfffffdf7ffffffdffff5dffffffffffffffffffffffea00000000000000000000000000000000000, [1217, 1219, 1220, 1221, 1224, 1225, 1226, 1227]), (0x80208000000000000008000000200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225]), (0x20000020800000000000a2000000000000000000000015fffffff7ffdffffea000000000000000000, [1218, 1219, 1220, 1221, 1224, 1225, 1226, 1227]), (0x2000000000080000000000008000000000008008280002000008000000000000008000000000000000000000000000000000000000000000000000000000000000000000000015ff7fffffffffffffff, [1218, 1219, 1221, 1223, 1224, 1225, 1226]), (0x200000000000000000000000000000000000008002000000000000000000000000, [1219, 1220, 1221, 1222, 1224, 1225, 1226, 1227]), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000, [1219, 1221, 1222, 1223, 1224, 1225, 1226])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs137 :
    Inputs 5443200000 840 70 1620000 1636697 3 1 need137 base137 gridL137 gridH137 panels137 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows137 : panels137.ok gridL137.out gridH137.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected137 : Needed14_137 :=
  bands doneL137 doneH137 inputs137 rows137
    (xs := needed14_137) (by decide +kernel)

end SunCheck14
end

-- Raster14R138
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL138 : Grid := ⟨5, 1429, (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 224, 251, 255, 269, 279, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 566, 575, 639, 647, 671, 674, 699, 755, 767, 799, 809, 839, 895, 944, 1007, 1049, 1119, 1133, 1151, 1199, 1259, 1279, 1295, 1343]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 55, 62, 63, 69, 74, 79, 89, 95, 99, 111, 119, 125, 134, 139, 143, 159, 161, 174, 179, 188, 199, 223, 224, 239, 251, 255, 269, 279, 287, 299, 335, 377, 399, 404, 447, 449, 524, 566, 575, 639, 674, 699, 755, 767, 799, 809, 839, 863, 895, 899, 944, 1119, 1133, 1151, 1199, 1295]), (0, [0, 1, 2, 3, 6, 8, 9, 11, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 39, 44, 47, 53, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 134, 139, 159, 161, 179, 188, 191, 209, 223, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 359, 377, 383, 404, 431, 447, 485, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1023, 1079, 1119, 1133, 1151, 1214, 1259, 1279, 1295, 1343]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 63, 69, 71, 79, 80, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 209, 215, 223, 239, 242, 251, 255, 269, 279, 287, 314, 335, 359, 383, 404, 419, 431, 447, 479, 485, 511, 539, 559, 566, 629, 639, 647, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1279])], subDigits 0x40000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040208000000000000000000009000000008000040000000000000001000000008000000000000000000000000040040000001000049050011000000017fffffffffffffffdf7fffffffffffffffffffffffffffff7ffffbfffffffffffffffeffffffff7ffffffffffffffffffffffffffffbffffffffffff7fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffff7ffffffffffffffffffffffffffffffffffffdffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffff7fffffffffffffbfffffffffffffffeffffffffffffffffffffffffffffffffffbffbffffffeffffbefaffeefffffffe8008000040000040200000000000000000000049000000000000040000010000000009000000000000008000000000000000000040040000001000041210011000000017fffffffbfffffffffffffffffffffffffffffbeffffffffffffffffffff 1556 0x400000000000000000000000000400000000000000000000000080000000000000000000000000000000000000000000000000000000000000000400000000010000410100110000000180000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL138 : gridL138.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH138 : Grid := ⟨12, 1769, (10, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 203, 217, 245, 273, 308, 329, 413, 441, 497, 553, 623, 665, 833, 889, 1001, 1113, 1337, 1673]), [(2, [0, 33, 99, 132, 198, 231, 297, 429]), (0, [0, 143, 286, 429, 715, 858, 1001, 1144, 1287, 1573]), (8, [0, 5, 15, 30, 35, 65, 75, 135, 155, 275, 315, 555, 635]), (5, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 69, 79, 111, 127, 139, 159, 223, 279]), (12, [0, 11, 22, 33, 44, 55, 374, 385, 451, 605, 649, 693, 759, 781, 869, 913, 979, 1045, 1144, 1221, 1309, 1375, 1397, 1529, 1573]), (1, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 297, 319, 341, 374, 385, 429, 451, 484, 605, 649, 1144])], subDigits 0x40181870482414182c064f011e0d09aa2484952d66508897814ec6f0e813c3aa94ea795136f1b40a3d79d965aeb296f8dbf99d65df3e1e6eabd787722f6de5939ea7579febd9e9b7caf4dcfe6d257fffbe27bdc37fb95a3bffff8eddbfebe5fc7dffdec37fd7ff35ef7affac9fbdffd97f97fff53ecbffffbffefeffe5fffbffbefdbffeffee37fffdffdefffefffbff9ffdddddffeeeefdffbffefefeff7dbf7f7febfbbfbfffdfdddfefffffd5ffefff7ffff7f7bff9f7efffd5ffbff3edefdfffcffffff7fef7ffffffffbffffedffffffbfffeffffffff7fffffffbfffffffffffffbfffffffffff7dfffefffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 18124 0x2000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000102000000000000000000002008000001000004000000020000000100000c0000000202008881403804c088060a205028012028a54ba0bd0a6a750e8310a6854982b436a3514eab78f285c2ed7a4ea7d4db3bd7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH138 : gridH138.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R138
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need138 : Fin 14 → ℕ := ![143, 11, 891, 89600, 1, 27, 1, 1, 675, 1, 7, 456192, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base138 : Fin 14 → ℕ := ![77220, 5940, 17820, 89600, 1, 540, 1, 1, 2700, 1, 3780, 456192, 5940, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels138 : Panels := ⟨1, 540, 5716, [], subDigits 0x8 20344 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffeefffffffe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [10, 11, 12, 14, 15, 16, 17, 18, 19]), (0x800000000000000800000000000000000000000000000000000020, [11, 12, 13, 14, 15, 16, 17, 18, 20]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 16, 17, 19, 20, 22]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 13, 14, 15, 17, 18, 19, 21]), (0x4000000000000000100000000000000000000000000000000000004000000000000000, [11, 12, 13, 14, 16, 17, 18, 19, 21]), (0x11000000017ff7ffffbfffffbfdf7fffffffffffffffffffb6ffffffff7ffffbfffffefffffffff6ffffffff7fffff7fffffffffffffffffffbffbffffffeffffb6da, [11, 12, 13, 15, 16, 17, 18, 19, 20]), (0x800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000000000000000800, [11, 12, 13, 15, 16, 17, 18, 19, 21]), (0x4000000000000000000000000000004000000000000000000001000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 17, 18, 19, 20]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000, [11, 12, 14, 15, 16, 18, 19, 20, 21]), (0x4, [11, 13, 16, 17, 18, 19, 21, 23]), (0x4000000000000000000000000800000000000000000000000000000000000000000000000000000000000000004000000000100004101, [12, 13, 14, 16, 17, 18, 19, 20, 21])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs138 :
    Inputs 5443200000 840 277 1620000 5508373 4 0 need138 base138 gridL138 gridH138 panels138 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows138 : panels138.ok gridL138.out gridH138.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected138 : Needed14_138 :=
  bands doneL138 doneH138 inputs138 rows138
    (xs := needed14_138) (by decide +kernel)

end SunCheck14
end

-- Raster14R145
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL145 : Grid := ⟨6, 1188, (6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 23, 24, 27, 29, 31, 34, 35, 39, 44, 49, 55, 59, 62, 63, 69, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151]), [(2, [0, 1, 2, 6, 11, 29, 34, 35]), (3, [0, 1, 2, 3, 4, 5, 6, 8, 23, 24, 27, 29, 34, 62, 63, 95, 174]), (0, [0, 1, 2, 4, 5, 6, 27, 34, 69, 71, 104, 161, 209, 215, 242, 279, 287, 314, 323, 335, 404, 431, 485, 503, 539, 566, 575, 629, 639, 671, 719, 755, 767, 809, 839, 863, 895, 944, 959, 971, 1023, 1079, 1119, 1133, 1151]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 63, 69, 71, 79, 80, 83, 95, 107, 111, 119, 125, 127, 134, 161, 179, 209, 223, 242, 251, 255, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 419, 431, 447, 479, 485, 503, 511, 559, 566, 575, 629, 639, 647, 671, 719, 755, 767, 809, 839, 895, 944, 959, 1023, 1079, 1119])], subDigits 0x1 7088 0x10000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL145 : gridL145.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH145 : Grid := ⟨11, 1607, (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 165, 187, 209, 220, 253, 264, 297, 319, 341, 374, 385, 429, 451, 484, 517, 539, 605, 649, 682, 693, 759, 781, 814, 869, 913, 979, 1045, 1089, 1144, 1221, 1309, 1375]), [(11, [0, 77, 154, 231, 308, 385, 539, 616, 693, 847, 1078, 1155]), (4, [0, 14, 21, 42, 56, 98, 126, 161, 210, 266, 336, 434, 546, 1106]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 792, 891, 1023, 1122, 1287]), (2, [0, 25, 50, 75, 150, 175, 200, 275, 325, 375, 425, 500, 575, 775, 875, 1025, 1175, 1375])], addDigits 0x1a0228118910143ac0004a0102006504b12032975880114aac00ac211420561089100248498090a026c04ac21160010909a1122404d0295c024c542a01242244c0da1520e04c0a01403080c0385b4220642900f0328490ab416244640481e0b2115891534ae478088164b444d0eb530320758891148ac488c81b6245612a3132a09118901a422c49ad3156021480bb1063044d0935901407c89a1963444889a1f424444090150b80658b05d4a64402da5b02a17d0b9010aa964098534be04c0d85262edf90c91d0ae80d0591a4b283c2b8000ae9588c81b2269692fb516b495da931961604c0d25d6341698ca1723446d0b97e026404ab21362ac680981f6248440b8560320f80f11b4de574a905743c46c19b1b4f25f51c0520fe9cd8d35b49a57c2e11f40851d2991a0a64790935f2348593da1363454509b1345685907273424c6dadb156364440d2136c642d8d87842286c2f01e0268e809b1d4ea44d8f85707684d8195e47ed741d85d4ae8ed1d91f0fe57d1f95903e9dd3eb5b4b85ed1f93f0241fd2fb3a4a617dbf34b03694dad877276c4c3fb726341790d2524ee469a9a5f42446c2320b47686d0d23b0aed68ad85f4a4ce98d91b07697d8f35e46684c9d81b41e57d1d0172b40fc0db1f0ba1fd2e9330249fdbbb3703c1fc1933b0b21dd8c33a4f687d3bb7f61455c3fa3b0eec4d3fb5f47446d2fb766f6ced0cb1f4a2cad0d85e4f4c680d37a4e6d719c01742e8cd01913476d7d0d85f43e14dbd05f27edfd1d33063c9f913b1b6361ad89a3d0be9b91d83a66e9ecbbb1b63e91d0f85746e4793f96f07e5452e21a4764ed9f35a6725dcbd2770668e929b7f46e5fc0d2176a60cd0d83827c969b79576361fc9da3e2f604d1d07f464949bdb3a2369752f31f0dc86d0d33b034cfc3f01a4b4dfc8821b0f0cad9d9576f0ddd9d03b47e96d9995f4f447c3986f074ced1f13f4561f88d25767cccc1d83a276ded3fb7263086119a3b6fe4799c91f47e8ac2fb334fcdfc0937b07296d1d83d61653d1fb174761b80d03b4765e93d85e47419526b1a466dbd9d22b4781e92585f4748ed8f9736368e59936f4660c9bc95b67e8fc0f3726760e81987f4fc02d1c97b4268ddbfb1b27e1ed1d17d450dfdbda3b6f6c4daf97b0769bc95a3b4665f91f85c4764ed2d83b0760fd9db7f476dfd3783f0768ed35b0b46edcdbd03b6f4ce90db7f6768ed3d12b6be8fc1da3f05ede91da7f652cfd9d9290fe55d9d1334765bd1d83f662c7d3d93b0d69dd89b3f452cfd9d87e2668d99d83b2fe0e9bdb196eaced1ab6f6fe8ed379170f4cac1d81b436ced1fb7d266dfd0c37f6561a41d97b61657d8da2f626de93e91a4765f52d87b4fe1fd1993b676cec3d03b4368b09d1790f2d4d9bb7f2348ccab83b47e8e5bba3a27a5c919a5f27e8ed3ab0b6fe47d99b7345e4ed1db31276dfc1d07f6e659d9da3327e1f91da3b2669e83ca3f47ede59913b4fa4ed3fa3f666d1c25933474cfc99a3b08ecedbd8796b096cbb9530768ed99a3f06acc99f93b2e68e09d32363604c1db576de4e51b3576de0fc189776304fc1801d0fe5fd9db38636dbc1583a2a28089c81f46eded3f83b420c6dbba6f4724ed2d33b47e4dc8d37f4728edbba3a636ca49985e466ced9d97247a06c1f93f4344cdbc1324a68ed089392048fd3333704617498b12266cdc8d9302a4c618fb1b6bec8cba8390ae8f91d01022e4cd16913434d75afa6f0a04cd09107036d4d99b1a2768c0a9a742784ed9d8774ee0ec0db3b6ee0840891b4f8c6d1db520249e40823261680cae27f2828758d3022ae88c299104744491ba1362ac493e010624cac0b9324620449ba36220c09850070321780297c0220601123a2220600c8070728240ab1042844881a134224ec001002268a40095342004007a3940e99d0c0106268b002918032005b0a1a220489840026200500011047044402a196004a52801323084008a6e020800802012060800c8020420480092002 2060 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH145 : gridH145.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R145
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need145 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 189, 1, 1, 691200, 1, 1, 891, 77, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base145 : Fin 14 → ℕ := ![146432, 4752, 14256, 10800, 1, 6048, 1, 1, 691200, 1, 1, 14256, 33264, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels145 : Panels := ⟨1, 432, 714096, [], subDigits 0x2 15180 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000, [1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668]), (0xfffffffffffffffffffffffff0000000000000000000, [1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669]), (0xfffffffffffffffffff, [1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs145 :
    Inputs 5443200000 840 352 1620000 6212879 4 1 need145 base145 gridL145 gridH145 panels145 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows145 : panels145.ok gridL145.out gridH145.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected145 : Needed14_145 :=
  bands doneL145 doneH145 inputs145 rows145
    (xs := needed14_145) (by decide +kernel)

end SunCheck14
end

-- Raster14R146
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL146 : Grid := ⟨6, 1243, (0, [0, 1, 3, 4, 5, 7, 8, 9, 14, 15, 19, 23, 24, 27, 29, 39, 41, 47, 53, 59, 63, 69, 74, 79, 89, 95, 99, 107, 111, 119, 125, 127, 139, 143, 159, 161, 167, 174, 179, 191, 199, 209, 223, 224, 239, 242, 251, 255, 269, 287, 314, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 39, 47, 49, 53, 55, 63, 69, 71, 79, 80, 89, 95, 99, 104, 111, 119, 127, 139, 149, 159, 167, 174, 188, 191, 199, 223, 224, 255, 279, 299, 319, 323, 349, 383, 399, 431, 447, 503, 539, 559, 639, 699, 799, 1119]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 20, 23, 24, 26, 27, 29, 34, 35, 44, 47, 53, 55, 59, 62, 63, 69, 71, 74, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 134, 139, 149, 159, 161, 174, 188, 224, 239, 251, 255, 269, 287, 299, 314, 323, 404, 431, 447, 503, 524, 539, 559, 566, 599, 674, 755, 944, 1007]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 179, 188, 191, 209, 215, 223, 239, 242, 255, 269, 279, 287, 314, 319, 323, 335, 359, 377, 383, 404, 431, 447, 479, 485, 503, 511, 539, 559, 566, 575, 629, 755, 809, 839, 971, 1119, 1133, 1214])], subDigits 0x40000000000000000000000000000000000000001000000000000000000000000000000000000000000040040000040000000000000000000000000000000000001000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000001040000000001240000400000000010000000040040000000000000400001000001000000000001001000010040040041000000000049000010001000000000000000000000000000000000001000000040000000000000000040000000000000000001000011000000040040000000001000000000000000000400040000000000000000000000001000040000040000000040000440000000000000400000050040000000001000000001000000041400000000040001040040001041000000001000011000000000040040000007ffffffffffffffffffffffbffffffefffffffffffeffeffeffeffffbeffefffffffbffb6bbffefffeffefffffffffe50041000001041000010000440000041411557ffffc01c1040041001041040000000001240000400040057fafffffffbfefbfffffbffbfffffffffffffffffaffffffffbeffefbffffffffbfffeffffffffffb6ffffefffefffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffbffbfffffbfffffffffeffffeeffffffffffffffffffff94010400000010400004000510000010504555fffff0070410010400410010000000400494400100010016 2732 0x40040000040000000000000000000000000040000000001040040000040000000400001000000000000000000000000050040000040000000000000000000000000000000000040000000000000000000000000000040000000000000040000000000000040000000001240000400000040000000000000000000000000000400040000000000000000000000000000040000040000000040000440000000000000400000000001000000000000000000000000040000000000040000040000001000000000000000000000000040000000000001401000000000040000400000000000050000000000000040000040000040000000000000000000000000000400000050041000000041000000000440000041411557ffefc01c1000000001001040000000001240000400040018000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL146 : gridL146.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH146 : Grid := ⟨11, 1942, (3, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 179, 191, 239, 255, 287, 319, 479, 719, 1151]), [(9, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425, 575]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 319]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 209, 539, 693, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 187, 253, 264, 693, 814, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749])], subDigits 0x11019090803418019058ae44e8c4fcd72a8a7bf2322379a31b33baf1ae31b9a18769beb94986fccbffcf7d3fae37be9eefbefb7d7f9e7bbff7bfbeff7bffffdff1ffffffe7ed3ffffff3deefffff6fbfffffb7d7ffbfffffffdfffbfdffff7ffffffffffffff77ffff6fffffffbfffffbdffbffffffffffbfffffffdfffffffeffeffffffffffffffffbffffdffffefbffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe 19524 0x2000000000000020000000000000000000000000000020000000100000000001042004080000410044080000000000800000000000000400000000000008008000040804080000000000000080200000400000000000000000000000000000000028000044120818020100040900108208000240b0002145410410521630044d4110ec842874544594727e5548954df1f670d55cd7d2e43c73d539b0e34d5c5bd90404058080c04040484344100765401cb7589344571d617dadf4351c75d4d99d3d5c45441df517975d5531f175bf7dff5dd7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH146 : gridH146.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R146
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need146 : Fin 14 → ℕ := ![3575, 11, 891, 1, 7, 691200, 1, 1, 27, 1, 25, 6237, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base146 : Fin 14 → ℕ := ![3575, 4158, 12474, 1, 378, 691200, 1, 1, 378, 1, 9450, 12474, 4158, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels146 : Panels := ⟨1, 378, 737805, [], subDigits 0x2 22904 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x200000000000000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1963]), (0x35df7dfffffdf7dffffdfffd77fffff7d7dd55000007fc7df7d77dffdf7df7ffffffdffdb5dfff7fff7ff5000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1958, 1960, 1961, 1963]), (0x8000008000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1957, 1959, 1961, 1962, 1964, 1970]), (0x200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1961, 1963, 1967]), (0x200000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1961, 1963, 1969]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1952, 1953, 1954, 1955, 1956, 1958, 1960, 1962, 1963, 1969]), (0x8000000000, [1952, 1953, 1954, 1955, 1957, 1959, 1960, 1961, 1962, 1964, 1966]), (0x200000000000000000000000000000000000000000000200002200000000000000000000, [1952, 1953, 1954, 1956, 1957, 1958, 1959, 1961, 1964, 1965, 1966]), (0x8000000000000000000000000000000000000000000000, [1952, 1953, 1955, 1956, 1957, 1959, 1961, 1962, 1964, 1965, 1966, 1970]), (0x2000000000000000000000000000000000200000000000000000000000000000000000000000, [1952, 1954, 1956, 1958, 1959, 1960, 1961, 1962, 1963, 1965, 1967]), (0x80000000000800000000022aafffdf0030000000000000000000000000000000000000002ff5ffffff, [1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963]), (0x8000000, [1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1963, 1964]), (0x8000000000000000000000000000000000000000000000000000000000000000000000, [1953, 1954, 1955, 1956, 1958, 1959, 1960, 1961, 1962, 1963, 1967]), (0x8000000000000008000000000248000080000000000000000, [1953, 1954, 1955, 1957, 1958, 1959, 1960, 1962, 1967, 1968]), (0x8000000000000200000000000000000000000000000000000000, [1953, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1964, 1967]), (0x8000000000000, [1953, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1966, 1967]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1953, 1955, 1956, 1958, 1959, 1960, 1962, 1963, 1967, 1970]), (0x8000000000000000000000000000000000000000000000000000000000000000, [1953, 1955, 1957, 1958, 1959, 1960, 1961, 1962, 1964, 1966, 1967]), (0x2008000000000200000000000000000280000000000000200000000000000000000000000000000000000000000000, [1954, 1955, 1956, 1957, 1958, 1959, 1960, 1962, 1963, 1964]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1954, 1955, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1968, 1969]), (0x2000000, [1954, 1956, 1957, 1958, 1959, 1960, 1961, 1963, 1965, 1968]), (0x200000000000000000000000000000000000, [1954, 1956, 1958, 1960, 1961, 1962, 1963, 1964, 1965, 1967, 1968, 1971])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs146 :
    Inputs 5443200000 840 115 1620000 5674893 3 1 need146 base146 gridL146 gridH146 panels146 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows146 : panels146.ok gridL146.out gridH146.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected146 : Needed14_146 :=
  bands doneL146 doneH146 inputs146 rows146
    (xs := needed14_146) (by decide +kernel)

end SunCheck14
end

-- Raster14R147
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL147 : Grid := ⟨4, 1243, (0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 149, 159, 161, 167, 174, 179, 188, 191, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 314, 319, 323, 335, 359, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 639, 647, 671, 674, 699, 719, 755, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1079, 1119, 1133, 1151, 1199, 1214]), [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 23, 24, 26, 31, 34, 35, 41, 55, 59, 63, 69, 83, 95, 99, 111, 125, 134, 149, 159, 161, 209, 279, 399, 449, 503, 524, 566, 575, 639, 699, 895, 899, 1007, 1049, 1119]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 41, 49, 53, 55, 62, 63, 69, 80, 83, 89, 95, 99, 107, 119, 149, 159, 174, 179, 199, 215, 223, 224, 239, 255, 314, 323, 335, 383, 399, 404, 431, 447, 479, 524, 559, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 944, 959, 1007, 1049, 1079, 1119, 1133]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 53, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 107, 111, 119, 125, 127, 134, 139, 143, 159, 161, 167, 188, 191, 209, 215, 223, 242, 255, 269, 279, 287, 314, 319, 359, 377, 404, 447, 479, 485, 503, 511, 539, 559, 566, 629, 639, 647, 671, 755, 809, 895, 944, 959, 971, 1007, 1023, 1079, 1119, 1133])], subDigits 0x100000000000000000000000000000000008 4584 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffe7e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e0000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL147 : gridL147.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH147 : Grid := ⟨11, 1942, (8, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 17, 19, 23, 29, 31, 35, 39, 44, 47, 59, 63, 71, 79, 89, 95, 119, 127, 143, 159, 191, 239, 255, 359, 383, 479, 511, 575, 1279]), [(9, [0, 25, 50, 75, 125, 175, 200, 275, 375, 425]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 792, 1023, 1287, 1617]), (7, [0, 1, 3, 4, 7, 9, 15, 19, 24, 31, 39, 49, 63, 79, 99, 127, 159, 199, 255]), (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 781, 869, 1045, 1089, 1309, 1397, 1573, 1639, 1749]), (0, [0, 11, 22, 33, 44, 55, 88, 253, 264, 319, 429, 539, 649, 693, 781, 814, 869, 979, 1045, 1089, 1309, 1397, 1573, 1639, 1749])], subDigits 0x45f77ce59a0111d5446932b1a6fcd85da35b4c384bfdb7b6096999de59fbcf39f7fd7efd73fefb9feffdf7fffdfcffddfb7afe7faffdffff9ffff7fefffffbfffeffddffff7ffeffffbfff7ffffffffffffffffff77ffffffffbffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 19548 0x8000000000000000000000000000000000000000000000000000000040000000000000001000000008000000000002000000000001000080008080800000400000000400400044484028220000063102000a090900810c8080008600400000a8200000c05040404020202020000011111000000880000004000040820200204000200000400000000028000000003490100000101940000024a0140002000220c100010a6aa49280b3a398a301e0b0a9bf8afbfedeeffdf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH147 : gridH147.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R147
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need147 : Fin 14 → ℕ := ![3575, 11, 6237, 1, 1, 691200, 1, 1, 27, 7, 25, 891, 11, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base147 : Fin 14 → ℕ := ![3575, 4158, 12474, 1, 1, 691200, 1, 1, 378, 378, 9450, 12474, 4158, 146432]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels147 : Panels := ⟨1, 378, 737805, [], subDigits 0x4 22936 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x3ff3f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1951, 1952, 1953, 1954, 1955, 1956, 1959, 1960, 1961, 1962, 1963]), (0xc0effffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffff, [1952, 1953, 1954, 1955, 1956, 1957, 1959, 1960, 1961, 1962, 1963]), (0x20000000000000000000000000000000000, [1952, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs147 :
    Inputs 5443200000 840 355 1620000 5676778 3 1 need147 base147 gridL147 gridH147 panels147 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows147 : panels147.ok gridL147.out gridH147.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected147 : Needed14_147 :=
  bands doneL147 doneH147 inputs147 rows147
    (xs := needed14_147) (by decide +kernel)

end SunCheck14
end

-- Raster14R148
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL148 : Grid := ⟨5, 787, (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 107, 111, 125, 127, 134, 139, 143, 149, 159, 161, 174, 188, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 349, 359, 377, 383, 399, 404, 447, 479, 503, 524, 539, 559, 566, 575, 599, 647, 674, 699, 719]), [(2, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 413, 441, 497, 518, 553, 560, 623, 665, 693, 749]), (0, [0, 8, 9, 11, 17, 25, 28, 33, 38, 47, 57, 73, 101, 105, 121, 153, 155, 173, 203, 233, 236, 249, 273, 308, 313, 317, 329, 353, 371, 377, 398, 425, 441, 473, 479, 497, 505, 533, 553, 560, 569, 623, 633, 641, 665, 713, 749, 761]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 53, 55, 59, 62, 63, 69, 71, 79, 80, 89, 95, 104, 107, 111, 119, 134, 139, 143, 159, 161, 179, 188, 191, 209, 215, 223, 239, 242, 251, 255, 287, 314, 319, 335, 359, 404, 431, 447, 511, 539, 575, 647])], 0x400000000000000000000000000000000000002000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000002000010000000000000000080000000000000000000000000000000000020100040840c001040900041344044705014109a1330c80c444267a0430d06482c40c04547cf28a28200204808a00223ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff155fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffdfefffbf7bf3ffefbf6fffbecbbfbb8fafebef6deccf37f3bbbd985fbcf2f9b7d3bf3fbab830d75d7dffdfb7f75ffddceaa00000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL148 : gridL148.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH148 : Grid := ⟨11, 1306, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 71, 79, 83, 89, 95, 104, 111, 119, 125, 139, 159, 167, 179, 191, 209, 223, 251, 287, 314, 319, 335, 359, 383, 447, 479, 559, 639, 719, 839]), [(0, [0, 11, 22, 33, 44, 869, 979, 1045, 1144, 1221]), (10, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627]), (1, [0, 33, 99, 132, 198, 231, 297, 429, 495, 627, 891, 1023]), (11, [0, 11, 22, 33, 121, 759, 781, 869, 979, 1045, 1144, 1221]), (2, [0, 5, 10, 15, 25, 30, 35, 40, 55, 65, 75, 100, 155, 235, 310, 355, 715]), (4, [0, 1, 3, 4, 6, 7, 9, 13, 15, 19, 27, 31, 34, 39, 55, 63, 79, 111, 127, 139, 159, 255, 279, 319, 447, 559, 639, 1119])], subDigits 0xeb7dfe75fdef7bcdfffdff7bffffffdffffffffbfffffffffffffffdfef7fffffbffffffffffffff7dfffffffffffffffffffffffffffffffffffffffff8 13516 0x80000100000000000200000800008021400105000051010104314846118e6958671ae631e00000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH148 : gridH148.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R148
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need148 : Fin 14 → ℕ := ![146432, 11, 891, 25, 1, 27, 7, 1, 691200, 1, 1, 891, 11, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base148 : Fin 14 → ℕ := ![146432, 5940, 17820, 2700, 7, 540, 7, 1, 691200, 1, 540, 17820, 5940, 25025]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels148 : Panels := ⟨1, 540, 708412, [], subDigits 0x8 15324 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xeaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1311, 1312, 1313, 1315]), (0x1557ffffffffffbffffffffffffffffffffffffdfefffbf7bf3ffefbf6fffbecbbfbb8fafebef65eccf37f33bbd985fbcf2f9b7d3bf3fbab830d75d7cffdfb7f75ffddc, [1312, 1313, 1314, 1315]), (0x800000000000000000000000000000000000000000000000000000000, [1312, 1313, 1314, 1316]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000100000000000000, [1312, 1314, 1315, 1317]), (0x80000000000000000000000000000000000020100040840c00104090004134404470501010921330c80c444267a0430d06482c40c04545cf08a28200204808a00223, [1313, 1314, 1315, 1316]), (0x4000000000000000000000000000000000000020000000000000000000000, [1313, 1315, 1316, 1318]), (0x20000000000000000000, [1314, 1315, 1316, 1317])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs148 :
    Inputs 5443200000 840 232 1620000 6180067 4 1 need148 base148 gridL148 gridH148 panels148 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows148 : panels148.ok gridL148.out gridH148.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected148 : Needed14_148 :=
  bands doneL148 doneH148 inputs148 rows148
    (xs := needed14_148) (by decide +kernel)

end SunCheck14
end

-- Raster14R149
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL149 : Grid := ⟨11, 1125, (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 55, 59, 62, 63, 69, 79, 80, 95, 104, 107, 111, 119, 127, 134, 139, 159, 188, 223, 239, 242, 251, 255, 279, 319, 404, 447, 485, 559, 629, 639]), [(0, [0, 143, 286, 429, 572, 715, 858]), (8, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 425, 500, 575, 650, 875]), (2, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 154, 187, 209, 264, 341, 583]), (11, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 187, 264, 319, 385, 451, 484, 517, 539, 583, 605, 693]), (5, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 308, 343, 371, 441, 553])], subDigits 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 9504 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL149 : gridL149.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH149 : Grid := ⟨11, 1498, (9, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 216, 243, 279, 306, 351, 441, 495, 621, 711, 891, 999, 1251, 1431]), [(0, [0, 99, 297, 396, 594, 693, 891, 1287]), (5, [0, 32, 64, 96, 224, 320, 384, 544]), (11, [0, 77, 154, 308, 385, 539, 616, 693, 847, 1078, 1155]), (2, [0, 25, 50, 75, 125, 150, 175, 200, 275, 325, 425, 500, 575, 675, 775, 1025]), (3, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711]), (6, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 72, 81, 102, 117, 147, 165, 207, 237, 297, 333, 417])], addDigits 0x8240249009040208008048208209240240040241249241048240248248249241209048249241201249208049049049249209041248241248249249041249209049248249249241241249248249249249049248249249209248209241249249248249249249249249249249249249249241249049249249249249249249249249249249249249249249249241249240209249049049049249249249249209240049249049209249249249249249249249241249249249249249249049249249241248249249249249249249249241249249049249209249249249249249249049209249249249049249249249249248249249249249249249249249249249249249249248209249249249249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249248249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249049249249249249249249209249249249049249049209249249249249249249249049249241249241249249249249001249209249241249249249248249241049248201248041249249009249209248201248248249248209209249249248249048041049041201201241240048040048009008001241208240200009048209001001000200240041 1856 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH149 : gridH149.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R149
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need149 : Fin 14 → ℕ := ![143, 2673, 11, 25, 243, 7, 256, 81, 25, 1, 243, 11, 77, 868725]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base149 : Fin 14 → ℕ := ![143, 42768, 11, 10800, 3888, 7, 6912, 1296, 25, 1, 3888, 11, 33264, 868725]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels149 : Panels := ⟨1, 432, 647136, [], subDigits 0x8 16108 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff, [1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519]), (0x2000000000000000000000000000000, [1502, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1521])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs149 :
    Inputs 5443200000 840 2 1620000 11873124 0 1 need149 base149 gridL149 gridH149 panels149 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows149 : panels149.ok gridL149.out gridH149.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected149 : Needed14_149 :=
  bands doneL149 doneH149 inputs149 rows149
    (xs := needed14_149) (by decide +kernel)

end SunCheck14
end

-- Raster14R150
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL150 : Grid := ⟨8, 1267, (8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 20, 23, 24, 27, 31, 34, 35, 39, 44, 47, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 149, 159, 161, 179, 188, 191, 199, 215, 224, 239, 242, 255, 279, 287, 299, 314, 319, 323, 359, 383, 399, 404, 419, 431, 449, 479, 485, 503, 511, 539, 559, 566, 575, 599, 629, 639, 699, 719, 755, 767, 799, 809, 839, 895, 944, 959, 1007, 1049, 1079, 1119, 1133, 1151, 1199]), [(5, [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 24, 39, 49, 53]), (0, [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 121, 143, 165, 264, 297, 374, 429, 451, 484, 517, 605, 649, 682, 693, 781, 814, 869, 880, 913, 979, 1045, 1089, 1144, 1177, 1221]), (6, [0, 7, 14, 21, 28, 35, 49, 56, 63, 77, 98, 105, 119, 133, 161, 168, 182, 203, 217, 245, 273, 308, 329, 343, 371, 413, 441, 497, 518, 553, 623, 665, 693, 749, 833, 889, 938, 1001, 1043]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 20, 24, 26, 27, 29, 31, 34, 35, 39, 41, 47, 49, 53, 59, 62, 63, 69, 71, 74, 83, 99, 104, 125, 134, 143, 149, 174, 319])], subDigits 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000002 7860 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL150 : gridL150.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH150 : Grid := ⟨10, 1667, (1, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 17, 20, 23, 27, 31, 35, 41, 47, 55, 62, 63, 71, 83, 95, 111, 125, 127, 143, 167, 191, 223, 251, 255, 287, 335, 383, 447, 503, 511, 575, 671, 767, 895, 1007, 1023, 1151, 1343, 1535]), [(9, [0, 99, 297, 396, 594, 693, 891, 1287, 1485]), (10, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287, 1573]), (0, [0, 9, 27, 36, 54, 63, 81, 117, 135, 171, 243, 279, 306, 351, 495, 567, 621, 711, 999, 1143, 1251, 1431]), (3, [0, 3, 9, 12, 18, 21, 27, 39, 45, 57, 81, 93, 102, 117, 165, 189, 207, 237, 333, 381, 417, 477, 669, 765, 837, 957, 1341]), (8, [0, 11, 22, 33, 44, 55, 66, 77, 99, 121, 143, 154, 165, 209, 220, 253, 297, 319, 341, 374, 429, 451, 517, 605, 649, 693, 759, 869, 913, 1045, 1144, 1221, 1309, 1397])], addDigits 0x8200009040010010002002000800000084000020040044300040828208048250219058640112c805280a00a4424001442100d0c0611491c80ac629081651638cd9ee1cb35f0dd322594ae541401cb84908a0852092182c32db798f59e5b9674bad7d3badc68f79e19534cfbbf7cfac56fff9eb5da6b65fc7ceb3f5fe7defbdf7fffdf9afb6f77cffeffdffb3fcfbffbffcbffdfeaf7dbff5e7b7dfeff7ffdff9efbeffcdffeffef5e9dffbd7edf9fdbdf9bffeffddfff7fdfffaff5f9ffdaffffbfffffffffffdbffff7befffef7effffffffffffffffdffffeffffffbfffbffbfffdfff7ffffffffffffff6ffffffddffffffe7ffffffff7fefdfffff7ffffff77ffff7fffffaffffffffff7fbffffefffbfbfffffefffffffffffffbfff7fffffffffffbffbfffffffffffffffffffff7fdfffefffffffffffffdffffffbff7f7fffffffbfffdffbfffffffffffffffafffffffffffffffffdb7fffffffffffffffbffffbffffffffffffffeffffffeffffefffffffffffffbfffef7ffffffffffeffffbffffffffffffffffeffeffffdfefbfffffbffffeffffffeefeffdeffffffffffbffffffffffffffffffffffffefbfffffffffeffbffffff7bffbeffffbffffffeffffffffffffbefffffffffff3fffffffffffffffeffffffffefeffffffffffffffffffffffffefbf7fffffffffff7effffff77fffffffffffffffffffffffffffffdfefffffffffffffffffff7ffbffffffbffffff3ffffefffffffffdfffffbffefffffffffffffffffff7ffebffffffffffffffffffffffffbfbf7dffffffffffffffffffe7fffffffffffffffdeefffffffffffffeffbfffeffbffeffafbefffffffbfffff7ffeef7df7fdfffffffffdffffefbfffe3fffbfffffeff7ffdf7bfbbfafb3efafffff7ffbff3fbffffcfbffffffffffdbefbf74fff7bfdffffff6fffdfdfefeff7fdbdbfbfff9ffbff77edbfffffdfffffffbfff7ecbffdef1f7bffffff6bfeffafd7df7f3fdff7ffffffbfff1febfffdeffbfffffffff7f7ff7ffffdefffb7effda7fff2ffdffebf2ffbfffffffebdffbfaffbfbffbfff7ffefdefdfedfffffffeffffe3ff7ff7fef9ffffffbdffffefffffbfff7fefffefffffffffdeffefff7bbfffff3d7fffbddfff7f77ffffdbffffefffffdcfd3fafdfbbdf7fe7fbff7ffe7fe5fdfbfffeffeffbffefef7ffffcfdffbf7dfbfbffb7fdfdddfbf7fffffff7fbfffffbbbfdffffff7fdffdfffffffffbbfffe3ffff7fffffff7f53f8fe5ffffbfffeeffdfff7effbffef7f77fefdffffffbfefffb7dbffffeffdfffffffef9fdffff2dbffdf7fffffd7ffffdedff7fb9da7fdfffbfffb77eff7dd9bfff767bfffaf7fdedcdbfefdfd7ffe7bffffffeffdff6ff77ffdfbf7ff9be6febb3dffbfffffbaff8dfbfbebd7c1bbffffbf5fefdefb5e35c0f9c69bf75feff9f89b1fc9ba759af3d3fbbcef677fddeedb7bffddeb7eff37cfbbf93f1fe77e8ac7ffb9efebf96faeaf539fdb6fedfbab5f2f2d27d4cb9b5bf9ff7f673fb9e59a7f01ea6d5f3dcf6ac9f98c729ad16addefbcf8af96f9f7ac33a87f3d2decffd7bb9bc679d22ecfb977cfddafefbedd96732f52d0619dfebdd7a71ff8cf618c3b9de63f3d3fdf11e05d082befe337fbabfb935e38881d0ab9b6beec758ffa0b4b31006b9cbe9fb805a639a33051ad7ebbe7dddfea63e869c32135f5d70f2198f77ff96d2ee4c1b77eec06baddb2f68fe5d88776abe5dfdbb3cf38c7849901b6bde31e89ae16bdf4b993fe6cb9e172be1553c329ce700e12fb7f772773b0ba80232b45f6ffc775ebbcc7b7355f05c17ebdf4c2ab050e49e735c53d26e3a0e255cab2eaa6443807f7a43cd7b8b17f2bf78046a7e6bc6c23a8730c679a2611f4a6bfc6d8d22a57e88f1cf20c17c1f43abec586bb99004c4e82b4eb86710cb3d36aba9955daf60302982b963bc13e585d929a62be390522a3620e622c8bd1c81202420a5222825dcdeabc0703409c13a4058024b086fbaab2c81d03d9093182262ad8a1641246a098e5542244a6542b1ec274aeb0365783c58e3c636bb968062aaa8298c2198c424886b1198301b0b86986f8cf3b8592b2406a269032a0da380e22f2146a1b12436867d92b71228e028446a28e675c9e27cf045600c0ea941c290355e038d1980030041e0bf832486c149a9d08e80a08d80942480f90d15d0b592b003a1b809000f20a2520888b18e144008072188334a6f12972f23682501a82a17285186104505000480100ca1286c03a0f80500a1100253a4487a02cd3d08804200104c51810000d037230022000b6901087012223d0429042a09430a412c00036920000408292842020000400d04b0840020250020c000a82000100800a2000000a000152c824005029120000004010225020000835024000000022114040024022804000020204020100000620080000000042a048201060c014000400000c142080000400100000084040000080200822910110000902c00800028000020000140861004004065000200200184628100000920000040440804c2300280088402008800222c4225048800261000000040098200101000004001040040050088020200040a002012084002100000000500000002010c020004200000100004000005104000800080020100000000004000080100000100000004000000000420000000400004000000400004000000000001000100000000104000000000500000000000000800000004000000004004 564 0x0⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH150 : gridH150.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R150
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need150 : Fin 14 → ℕ := ![34749, 78848, 11, 243, 5, 1, 81, 1, 7, 1244160, 1, 11, 2673, 143]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base150 : Fin 14 → ℕ := ![34749, 78848, 11, 1215, 135, 1, 405, 1, 7, 1244160, 1, 1485, 13365, 19305]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels150 : Panels := ⟨1, 135, 677669, [], subDigits 0x8 21476 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x7fffffffffffffffffffffffffffffffff, [5021, 5022, 5023, 5024, 5025, 5026, 5027, 5028, 5029, 5030, 5031, 5032, 5034, 5035, 5037, 5038, 5039, 5040, 5041, 5042, 5045, 5046, 5048, 5049, 5051, 5052, 5053, 5055, 5056, 5059, 5060, 5061, 5062, 5063, 5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071, 5072, 5073, 5074, 5075, 5076, 5077, 5079, 5080, 5081, 5083, 5084, 5086, 5087, 5088, 5089, 5090, 5091])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs150 :
    Inputs 5443200000 840 111 1620000 11710683 2 3 need150 base150 gridL150 gridH150 panels150 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows150 : panels150.ok gridL150.out gridH150.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected150 : Needed14_150 :=
  bands doneL150 doneH150 inputs150 rows150
    (xs := needed14_150) (by decide +kernel)

end SunCheck14
end

-- Raster14R151
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL151 : Grid := ⟨13, 1295, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 899, 944, 959, 971, 1049, 1119, 1133, 1151, 1214, 1259]), [(2, [0, 891]), (11, [0, 891]), (13, [0, 1001]), (0, [0, 143, 286, 429, 572, 715, 858, 1001, 1144, 1287]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 377, 383, 399, 404, 419, 431, 447, 449, 479, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 959, 1007, 1079, 1119, 1133, 1151, 1199, 1259, 1279]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 71, 74, 79, 80, 83, 89, 95, 99, 104, 107, 111, 119, 125, 127, 134, 139, 143, 149, 159, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 224, 239, 242, 251, 255, 269, 279, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 511, 524, 539, 559, 566, 575, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863, 895, 899, 944, 959, 971, 1007, 1049, 1119, 1133, 1199])], addDigits 0x10110010010010440004100000050001401035301300213180301190318210b4c10120900931838120901b80811102910300c8c105905c0010438081080411184403591100080000190102000841000011084500481002400605001040401401040205008001001031428041100041101221001000100040000004000410008000500000200010409500001000200000040012002001012081001010418002450050002011011411c22490d924964b30c2e3a0da99ec9b99b89a9fad9b3d29faf96cf8fb2cbe8bacca99ae9ecb6e9ecbad9acfadbae96e9eebeebad9faabfb3ebeabfeffcbbfea9daafee9efbfef6e9afb7fe9bfbe8ebefe3adbedaea22bbca2eaae8b0eaef228e04a009290000442b000480092404400002081930c10502070004240838424830800000e5540c204040800020000000044080400484000400804004c0944040010086040480448080048052018004002000000440000280a85000c020886d728210020000900000000000280080000000000000480000400000020804000000820400800000000000000820000000000000020000002080002000080000000000000000804000004000000000000000000400800000004400020000404000c008001000000800000800000000000020000000000000000800000000000000000200000000000000000422020000400000000100800020404804100000024001000000210000000800a008002000000008002040042000000000000008000000002800c0020208a000082a34a00088a02888b10000084000086a028a028280a0800b040208aa028008aa086004000000c8200010020000002000010000088086020400000024004104000021500802800834520000094106020b30004004020c30c24d26d06d320b44f2c141025a6017426406060622083c2000a8012045340640304b1412004902064404060024006900115104106004100614104010010400402000114001000012400000000400000002000020100400000000020400000000000000000000000000000400100000000020100000040000000000100000000003044000000004000000000000000000000000000000000000010000000000000000000000000002100001200000000000100000000800000000000000000000000000040000000000000000081009800000000200201000009001000000000000091000208001040040040000001000001000001080101021000000000000000000000001000800810000000000000d02800000000000000080000002800004024000002009000008800000000000002100008000000020040000008000810008000000000000000000000020000002840000000010000000008000000000000000000200000000000000000000000000000000008000008000000000000000000000040000000004000000000200000000000000000000000110000000000400000100000011000040010000100010000000000000000000000000000000100000002104010000000000040011040400400000000000110040150110008000010012000084100001100010000100044040440104000540906000c0040010010010600001000011010010010081410002000040004100000004001000000004095000000000000000400000000010120800010104100004000500060110014104200909024144b30004020d210c40110b080930d183821f05044409304a483080a000e144342860009088fada6e86214ca4ebad8f026fc0ca6aa5eff43b7829d2a7ee169eccb6a82ebfda8bb9ec6be0c0695edae222b9c8240ac8b8a86d22822008820200008210000000a0000000020010060000420420c0200080040000080000000002080000000050040082490082003402400480002000003000000002004002000008010000000040020200009802800001090020010002060400c438c00f24c0453209c4f241414242601640040600042208a00000091020012c06443860051200511a22000481880c10a0102100002028008004100a6102010c00502000b060000320104800802604152c00640182a280245811004015001000080801081010008c12080110001000012086004042010c0001401008004042201001401020002100000183001000004100000000044040454040000410000040000405580000000200041048000002001010088061050450400400052002011001410080c0260a418090008092c4050008117010a00018f288b0404040020209210a00a20a0c12b00db08a50c88cda8e9c26326cbab208120a9802aaa12660282082c420ca0012a82f048a07804261a26a05f40b0292fbe93c40213a0a4824801c34f25524d0fd320944f8d31922d2f21e60240600cc02086800801000b4c114164834428e1800c1020249260000240030000140000030800014110048000384014020001043400100526100000004010000002000040814000080800001421000400902000020c02008072842400012808c90c1e000303000982a40d24040910005000020028922d49970110901f31d0cf8146c8e5050ef0aa103a402046860a694c530482832b04e050347241469b4d611018c0135564002020810020022820905024050100004120004020014010900134900020104800140141920120820a000009201000008 464 0x2455f0ff1d4111000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL151 : gridL151.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH151 : Grid := ⟨11, 1625, (0, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 209, 220, 264, 297, 374, 385, 451, 539, 583, 649, 759, 880, 913, 979, 1089, 1144, 1177, 1375]), [(5, [0, 14, 28, 56, 98, 168, 182, 308, 518]), (4, [0, 9, 27, 36, 54, 81, 117, 171, 216, 243, 306, 441]), (7, [0, 9, 27, 36, 54, 81, 117, 171, 216, 243, 306, 441, 891, 1251]), (3, [0, 5, 10, 15, 25, 30, 40, 55, 65, 85, 100, 130, 135, 175, 205, 265, 400]), (11, [0, 11, 22, 33, 44, 55, 66, 88, 99, 121, 143, 154, 913, 979, 1089, 1144, 1177, 1375, 1474]), (8, [0, 5, 10, 15, 25, 30, 40, 55, 65, 85, 100, 130, 135, 175, 205, 265, 310, 400, 415, 535, 625, 940, 1255])], subDigits 0x31f38fffe7e33dedf7fffbffcf7efff7bff7e3bf7bbeeffffdfe7fbcf3df7f7bf6bfbcffffcfbffff7fadbffdaeffbf367fff77fff77ffeffb69fffffb7dd77ffbfffff5bffdbffaedfbffffff5fffffff7fbfffffffffff3fffdfbffffffeffffbfdfffffbffff7fffeffeb6bfdfebfffffffffffe7ffffffffbfbbf7ff3ffff7fffff7fffff6f77fff7f7ffffbfffffbfffffffffffffffffffff8 15712 0x4000000000000100000000000004000000000000000000000004000100800800000004000000100000000000000100000000000000800000004000800800004000020000824800104020000900820004904000024000100040028004920120800800260920020024120105044000d2028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH151 : gridH151.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R151
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need151 : Fin 14 → ℕ := ![143, 11, 891, 1, 5, 27, 1792, 1, 27, 5, 1, 891, 11, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base151 : Fin 14 → ℕ := ![143, 8448, 891, 1, 3840, 6912, 5376, 1, 6912, 3840, 1, 891, 8448, 1001]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels151 : Panels := ⟨1, 768, 1248000, [], subDigits 0x1 18584 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x10000000000000, [1625, 1626, 1628, 1639]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1626, 1634, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1628, 1638]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1629, 1638]), (0x100000000, [1625, 1627, 1634, 1645]), (0x24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1635, 1638]), (0x8000000000000000, [1625, 1627, 1635, 1645]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000, [1625, 1627, 1636, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1637, 1644]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1627, 1639, 1643]), (0x401000011000000000080000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040200a080000000000, [1625, 1628, 1632, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1628, 1633, 1638]), (0x4000000004000000000, [1625, 1628, 1639, 1641]), (0x40000000000000000000000000000000000000000000000000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000, [1625, 1628, 1639, 1643]), (0x800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1629, 1630, 1638]), (0x20000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1629, 1631, 1638]), (0x10000004100000000010000100000000000104000140100000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040005000001000000, [1625, 1629, 1633, 1644]), (0x100000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110040150010000000, [1625, 1630, 1634, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1631, 1638, 1642]), (0x100000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1632, 1635, 1643]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1632, 1639, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1625, 1635, 1639, 1643]), (0x20000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000, [1625, 1642, 1644]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1628, 1638]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1629, 1638]), (0x4000000000000000000000000, [1626, 1627, 1629, 1640]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1634, 1643]), (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1635, 1638]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000001080000001000000000000000000000000000000010000000000000000000000000000000000000002000000, [1626, 1627, 1636, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1638, 1642]), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1627, 1638, 1645]), (0x400000000000004000000000000000000000000004000000000000000000000, [1626, 1628, 1629, 1639]), (0x800, [1626, 1628, 1630, 1639]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1630, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000, [1626, 1628, 1631, 1638]), (0x400000000002000000000000000000100000100000400000000000000000000020000000100800d20c042000248a0000020a800220000460202000c0204800128006000207000021a0420000080010420000000000000020000000, [1626, 1628, 1632, 1643]), (0x4000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1633, 1644]), (0x800000000000000000000000000000000000000000000000000, [1626, 1628, 1636, 1640]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000800004, [1626, 1628, 1636, 1643]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1628, 1637, 1644]), (0x100000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000, [1626, 1628, 1638, 1645]), (0x1000a00000100080000000000001000000000000000000800000000000000000000800000000000000800000000000800000000000200000000000004000000000000000000000000000000000000000, [1626, 1628, 1643]), (0x4004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1629, 1631, 1638]), (0x10000000080000001000000000000040040400000000000000000400000000100002000010000010000000000010000000000400041000000040000000000040110000000000000004000000000101000000101040000000000000000000101, [1626, 1629, 1633, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000, [1626, 1629, 1636, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1629, 1640, 1642]), (0x4000000000000000000000000000000000000, [1626, 1630, 1632, 1642]), (0x10000000000400000000000010000000010000100010000000000000000000000000000000100000002000000000000000040010040000000000000000000000000000000000, [1626, 1630, 1634, 1645]), (0x2004000000000000000000020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000, [1626, 1630, 1638]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1630, 1641, 1643]), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1632, 1635, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000, [1626, 1632, 1639, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1633, 1644, 1645]), (0x800000000002000002800000000800880810000000000002a00820000800000000000008802800820000000000000c8000000000000002000000000080086000000000020004000000020100000800000000000000002020800000000020000, [1626, 1639, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1626, 1640, 1641, 1643]), (0x40001001000001000000000000000008000100000200000000000000000800100001000004000000000001040000000000000000000000000000, [1626, 1643, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1631, 1643]), (0x800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1635, 1638]), (0x8000000000000000000000000000000000000000000008000000000000000001000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1636, 1643]), (0x800000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1638, 1640]), (0x1000000000000000000000000000000000000000000000000208000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000, [1627, 1628, 1639, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1628, 1643, 1644]), (0x100000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100040, [1627, 1629, 1633, 1644]), (0x10000000000000001000000000000000000000000000000000000, [1627, 1630, 1634, 1645]), (0xc00524c045320944f0410102426016400406000402082000000000200104064030400410004102020004000004002000010000002000000410004000010400402000104000000010400000000400000000000000000400000000000000000000, [1627, 1630, 1638]), (0x800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1631, 1633, 1643]), (0x200000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1631, 1639]), (0x200000000000000000000000000000000000000000000000000000000, [1627, 1632, 1635, 1643]), (0x200000000000000000200000000000000000000000000000, [1627, 1632, 1640, 1643]), (0x100000000000000000000000000000000000000000000000000000000, [1627, 1634, 1644]), (0x8000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1635, 1639, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1635, 1643]), (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000, [1627, 1637, 1638]), (0x8000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1639, 1643, 1644]), (0x8000000000000000000000000000000000000000000000000000000000000000000000, [1627, 1639, 1643, 1645]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000020001000000000000000000000000000000000000000000000000000000000000000000, [1627, 1640, 1644]), (0x100000009000000000000800800000000000004800004000000000040000000004008000000000000000000000000000000000000000000000000800000000000000000040000040000000000000000000000000000000000000000040000000, [1627, 1641, 1643]), (0x8000000000000000200000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1629, 1639, 1643]), (0x80000000000000000000000000000080000000000000080000002000000010082000008088080080000000002008000000000a2102000800000000800000002000080080020000280040010282802018000000000000000000, [1628, 1630, 1632, 1643]), (0x4000000000000000000000000000000, [1628, 1630, 1639, 1641]), (0x200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000, [1628, 1630, 1639, 1643]), (0x1000000000000000000000000000020000000000000000000000000000000000000000000000020000000020000000000000000020000000000000020000080000000000000000000080000000000000000000000000000000, [1628, 1631, 1632, 1643]), (0x800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1631, 1633, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1631, 1635, 1638]), (0x800000000000000000000, [1628, 1631, 1637, 1644]), (0x80020000800000000080000000000010000000400000400000000000000000000000020000000000400400000000000010020000000000000000000000020000000000000100000000400002000010020000010100000100000004000430, [1628, 1631, 1639]), (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1632, 1635, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1632, 1639, 1643]), (0x800000000, [1628, 1632, 1640]), (0x800000000000000000000000000000000000000000000000000000000000000000200000000000000000000000, [1628, 1632, 1640, 1643]), (0x40000000000000000000000000000000000000000000000000000000000000000000001000040000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000, [1628, 1634, 1636, 1643]), (0x10000000000000000000000000000000002000000000010000000000000000000000000000000000000000000000000000000000000008000000000000000000000, [1628, 1635, 1645]), (0x800000000000000000000000000000000000000000000000, [1628, 1636, 1640, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1640, 1641, 1643]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000, [1628, 1640, 1644, 1645]), (0x8000200000000000008000040000000000000000000000000000000000000000000004100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000, [1628, 1642, 1644]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1630, 1631, 1638]), (0x40000000000000000000, [1629, 1630, 1641, 1645]), (0x20000000000000000000000000000000000000000000000000000, [1629, 1630, 1643, 1644]), (0x100000000000000000000000000000000000000000000040000000000000000000000000000008000000000000000000000200000000, [1629, 1631, 1633, 1644]), (0x200000000000000000000000000000000000000, [1629, 1631, 1643, 1644]), (0x400000000000000000404000000000000000000000000000000000000800000000000000004000000000000000000000000000, [1629, 1632, 1640]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1635, 1639, 1643]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1636, 1639, 1643]), (0x100000000000000000000000000000000000000000000000, [1629, 1637, 1645]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1629, 1639, 1640]), (0x40000000000000000000000000000000000000000000000000001000000000000008000000000000000000000000000000002000000000000000200000000000, [1629, 1643, 1645]), (0x800000000000000000000000000000000000000000000000000000008000000000000000000000000008, [1630, 1631, 1641, 1643]), (0x200000000000000000000000000000000000000000000000000000000000, [1630, 1632, 1640, 1643]), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1630, 1635, 1639, 1643]), (0x200000000000000000000000000000000000000000, [1630, 1637, 1640, 1644]), (0x2000000000000000000000000000000040000000400002000000400000000000000000000000000000000004100000000000000000000000010000000000000000000000000000000000000000000000000000000000000000400000000, [1631, 1633, 1638]), (0x8000, [1631, 1634, 1641, 1645]), (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1631, 1635, 1643]), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000, [1631, 1636, 1641, 1643]), (0x4000, [1631, 1641, 1642]), (0x200000000000000000, [1631, 1642, 1644]), (0x4000000000000000000000000400000000000000000000000000000, [1632, 1634, 1639]), (0x420090900004423000400092004400002080930c10102070004040830424830800000e14404204000800020000000004080400484000400804004c0940040010086040480448080048052018000002000000440000280880000c020886d2282, [1632, 1642, 1643]), (0x1000001000000000000000000000000000000520020020108000109030021004800000900131828120100100800102800300888104801c000001808000001000400009000000000, [1632, 1643, 1645]), (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1633, 1637, 1645]), (0x800000000000000000000000000000200000000000000000000000000000000, [1633, 1643, 1644]), (0x80001000000000200001000008001000000000000091000000000040000040000000000001000000000100000000000000000000000000001000000000000000000000002000000000000000000000000000000, [1636, 1638, 1643]), (0x800000000000000000000000000000000, [1636, 1639, 1640, 1643]), (0x400000000000020000000000000000000000000000003040000000000000000000000000000000000000000000000010000000000000000000000000000000001000000000000100000000000000000000000000000, [1637, 1639, 1644]), (0x100000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [1637, 1642, 1644]), (0x400020000000000000100000000000004100000000000000000010000000000000000000000000000000000000000000000000000000000, [1638, 1640, 1645]), (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000, [1638, 1643, 1645]), (0x2000000000000000000000000000000208000000008000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000, [1639, 1641, 1643]), (0x200000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000, [1641, 1643, 1645])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs151 :
    Inputs 5443200000 840 106 1296000 306472 0 1 need151 base151 gridL151 gridH151 panels151 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows151 : panels151.ok gridL151.out gridH151.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected151 : Needed14_151 :=
  bands doneL151 doneH151 inputs151 rows151
    (xs := needed14_151) (by decide +kernel)

end SunCheck14
end

-- Raster14R152
section
namespace SunCheck14
open SunRaster

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridL152 : Grid := ⟨10, 1152, (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 34, 35, 39, 41, 44, 47, 49, 53, 55, 59, 62, 63, 69, 74, 79, 80, 83, 89, 95, 99, 104, 107, 119, 125, 127, 134, 139, 143, 149, 161, 167, 174, 179, 188, 191, 199, 209, 215, 223, 239, 242, 251, 255, 287, 299, 314, 319, 323, 335, 349, 359, 377, 383, 399, 404, 419, 431, 447, 449, 479, 485, 503, 524, 539, 559, 566, 575, 599, 629, 639, 647, 671, 674, 699, 719, 755, 767, 799, 809, 839, 863]), [(6, [0, 512, 1024]), (0, [0, 143, 286, 429, 572, 715, 858, 1001]), (7, [0, 1, 2, 3, 4, 6, 7, 9, 14, 24, 35, 44, 47, 53, 69, 74, 80, 104]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 20, 26, 31, 35, 47, 55, 59, 62, 63, 69, 80, 89, 107, 125, 127, 134, 143, 159, 167, 179, 188, 191, 209, 215, 223, 255, 269, 319, 335, 359, 377, 383, 404, 431, 447, 511, 559, 647]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 19, 23, 26, 27, 29, 31, 34, 39, 44, 47, 55, 59, 62, 63, 69, 71, 79, 95, 107, 111, 119, 125, 127, 139, 159, 161, 188, 191, 223, 251, 255, 279, 319, 404, 419, 431, 447, 503, 511, 559, 566, 639, 671, 809, 895, 959])], subDigits 0x4 9448 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneL152 : gridL152.ok = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def gridH152 : Grid := ⟨11, 1267, (11, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045]), [(7, [0, 5, 15, 35, 75, 155, 315, 635]), (1, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (10, [0, 33, 99, 132, 231, 297, 495, 627, 1023]), (4, [0, 1, 3, 4, 7, 9, 15, 19, 31, 39, 63, 79, 127, 159, 255, 319, 511, 639]), (2, [0, 5, 10, 15, 25, 35, 40, 55, 75, 85, 115, 155, 175, 235, 315, 355, 475, 635, 715, 955]), (0, [0, 11, 22, 33, 44, 55, 77, 88, 99, 121, 154, 165, 187, 209, 253, 319, 341, 385, 429, 484, 517, 649, 693, 781, 869, 979, 1045])], subDigits 0x41561282380c05918461045029102371b72190ba51da52503a654cb39763d455c3b5daabc1daef4de3f77996d1bf1541f84109d548188521af6493d05992d142dd7b746f34a1be2d3477e7bd9c797bdcef7dffcfbfcd77cffffb7ffb79fffffbfedddff6feffefdffffff7ffffeffbffffcf79ff6feff77edeffff9fc7f5efcef9ffff77ed7ffff3fdfffff3eefffebb7efff6fdffddfebe7ff7f7fe3f6bfbfe9fffbffbeffdffffffeafafbfdfffef7ef67fff7cff7fff3fffd7ffbdf77fffeeffffbfffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffeffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffbffffffffffffeffffeffffffffffffffbffffffbffffffffffffffffffbffffffffbfffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffbffffffeffffeffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 8444 0x1000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000040000000000000004000000008200000040000000200040000000000000000000000080000000000004000000010250000000400010001010000100400000002000046600208020400002001000000440400880203602041042052028114680a0040a0840002488620280400843402005108814042905980220830e5209041e4dac907644b442e1450863808a047b006318ebc0b048a98e8aa3a4720de25a2132b0febdfc18324a3aaee03daeb5274739e8bbdbbef4ed4f0cfee3b6ba6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem doneH152 : gridH152.ok = true := by decide +kernel

end SunCheck14
end

-- LocalK14R152
section
namespace SunCheck14
open SunRaster SunBands

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def need152 : Fin 14 → ℕ := ![143, 77, 891, 25, 1, 27, 256, 1, 4725, 1, 1, 891, 11, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def base152 : Fin 14 → ℕ := ![143, 10395, 31185, 4725, 1, 945, 256, 1, 4725, 1, 1, 31185, 10395, 3575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
def panels152 : Panels := ⟨1, 945, 1197315, [], subDigits 0x8 14276 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [(0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276])]⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem inputs152 :
    Inputs 5443200000 840 202 1296000 645281 0 1 need152 base152 gridL152 gridH152 panels152 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem rows152 : panels152.ok gridL152.out gridH152.out = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem selected152 : Needed14_152 :=
  bands doneL152 doneH152 inputs152 rows152
    (xs := needed14_152) (by decide +kernel)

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
theorem item128_0 : Run 14 5443200000 (5443200000/4) 638703741 650691741 :=
  selected128 (needed14_128[0]) (List.getElem_mem _)
theorem item129_0 : Run 14 5443200000 (5443200000/4) 505376136 505834920 :=
  selected129 (needed14_129[0]) (List.getElem_mem _)
theorem item129_1 : Run 14 5443200000 (5443200000/4) 506616840 506885544 :=
  selected129 (needed14_129[1]) (List.getElem_mem _)
theorem item130_0 : Run 14 5443200000 (5443200000/4) 509697801 524216025 :=
  selected130 (needed14_130[0]) (List.getElem_mem _)
theorem item131_0 : Run 14 5443200000 (5443200000/4) 612832279 625729207 :=
  selected131 (needed14_131[0]) (List.getElem_mem _)
theorem item134_0 : Run 14 5443200000 (5443200000/4) 462208974 472424046 :=
  selected134 (needed14_134[0]) (List.getElem_mem _)
theorem item134_1 : Run 14 5443200000 (5443200000/4) 472429230 472569198 :=
  selected134 (needed14_134[1]) (List.getElem_mem _)
theorem item135_0 : Run 14 5443200000 (5443200000/4) 543104937 553766049 :=
  selected135 (needed14_135[0]) (List.getElem_mem _)
theorem item136_0 : Run 14 5443200000 (5443200000/4) 430038923 437944523 :=
  selected136 (needed14_136[0]) (List.getElem_mem _)
theorem item137_0 : Run 14 5443200000 (5443200000/4) 117693497 126951257 :=
  selected137 (needed14_137[0]) (List.getElem_mem _)
theorem item138_0 : Run 14 5443200000 (5443200000/4) 454506493 465235753 :=
  selected138 (needed14_138[0]) (List.getElem_mem _)
theorem item145_0 : Run 14 5443200000 (5443200000/4) 578057759 583011071 :=
  selected145 (needed14_145[0]) (List.getElem_mem _)
theorem item146_0 : Run 14 5443200000 (5443200000/4) 192935013 200632983 :=
  selected146 (needed14_146[0]) (List.getElem_mem _)
theorem item147_0 : Run 14 5443200000 (5443200000/4) 581982598 589447342 :=
  selected147 (needed14_147[0]) (List.getElem_mem _)
theorem item148_0 : Run 14 5443200000 (5443200000/4) 382839247 390296647 :=
  selected148 (needed14_148[0]) (List.getElem_mem _)
theorem item149_0 : Run 14 5443200000 (5443200000/4) 16564644 22073076 :=
  selected149 (needed14_149[0]) (List.getElem_mem _)
theorem item150_0 : Run 14 5443200000 (5443200000/4) 192284928 194430348 :=
  selected150 (needed14_150[0]) (List.getElem_mem _)
theorem item151_0 : Run 14 5443200000 (5443200000/5) 140338216 151954984 :=
  selected151 (needed14_151[0]) (List.getElem_mem _)
theorem item152_0 : Run 14 5443200000 (5443200000/5) 264221441 275930936 :=
  selected152 (needed14_152[0]) (List.getElem_mem _)
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  exact ⟨⟨⟨⟨orient (d := 4) item128_0 (by decide),orient (d := 4) item129_0 (by decide)⟩,⟨orient (d := 4) item129_1 (by decide),orient (d := 4) item130_0 (by decide)⟩⟩,⟨⟨orient (d := 4) item131_0 (by decide),orient (d := 4) item134_0 (by decide)⟩,⟨orient (d := 4) item134_1 (by decide),⟨orient (d := 4) item135_0 (by decide),orient (d := 4) item136_0 (by decide)⟩⟩⟩⟩,⟨⟨⟨orient (d := 4) item137_0 (by decide),orient (d := 4) item138_0 (by decide)⟩,⟨orient (d := 4) item145_0 (by decide),⟨orient (d := 4) item146_0 (by decide),orient (d := 4) item147_0 (by decide)⟩⟩⟩,⟨⟨orient (d := 4) item148_0 (by decide),orient (d := 4) item149_0 (by decide)⟩,⟨orient (d := 4) item150_0 (by decide),⟨orient (d := 5) item151_0 (by decide),orient (d := 5) item152_0 (by decide)⟩⟩⟩⟩⟩
